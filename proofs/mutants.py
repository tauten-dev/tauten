#!/usr/bin/env python3
"""Mutant calibration for the proofs gate (docs/proofs/README.md).

Adapted from writfold's proofs/mutants.py. Every translated kernel function
gets at least one semantic mutation of its Rust source. For each: copy the
crate, apply the mutation, translate it exactly as the gate does
(proofs/extract.sh), build the theorems against the mutated translation in a
scratch copy of the lake project, and require the build to FAIL so that
exactly the named claims are broken: no other claim may break, and the
translation itself must still type-check. A proof that survives its mutant
proves nothing; a failure anywhere else is noise, not calibration.

Macro mutants (P3) mutate crates/tauten-macros/src/lib.rs instead: the
instance crate crates/tauten-proof-instances is translated through the
mutated macros (in a scratch copy of the crates it reaches), and the claims
about the macros' expansion must break. A mutant with `audit` set must
instead fail the constructor audit in Audit.lean, with that text, and break
no claim: a refined value built outside `try_new` is caught by the
enumeration, not by a theorem.

A claim is broken when its own proof fails, or when it depends (through
Lean's axiom closure: the failed proof becomes `sorryAx`) on a lemma whose
proof fails. The ratchet claims (P2) are proved from shared refinement
lemmas (`apply_spec`, `stale_spec`, ...), so a mutant of a ratchet function
breaks every claim proved through that function's lemma, and such helper
lemmas may fail as long as only the named claims break. To find the
dependents, a reporter is appended to every theorem file of the scratch
copy; it logs `SORRY_DEPENDENT <name>` for each theorem whose axioms
include `sorryAx`.

    python3 proofs/mutants.py [mutant-name ...]
"""
from dataclasses import dataclass
from pathlib import Path
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PROOFS = ROOT / "proofs"
KERNEL = ROOT / "crates" / "tauten-check-kernel"
INSTANCES = ROOT / "crates" / "tauten-proof-instances"
MACROS = ROOT / "crates" / "tauten-macros"
# The instance crate and what its translation loads (tauten names the kernel
# as an optional path dependency, so cargo needs its manifest).
INSTANCE_TREE = ("tauten-proof-instances", "tauten", "tauten-macros", "tauten-check-kernel")


@dataclass(frozen=True)
class Mutant:
    name: str
    file: str
    before: str
    after: str
    fails: tuple[str, ...]
    # "kernel": `file` is in crates/tauten-check-kernel/src; "macros": in
    # crates/tauten-macros/src; "runtime": in crates/tauten/src. For the
    # last two the instance crate is re-translated.
    crate: str = "kernel"
    # Expected text of an Audit.lean error, for a mutant only the audit catches.
    audit: str | None = None


T = "Tauten.Kernel."

# Every ratchet claim proved through `apply_spec`.
APPLY = (T + "apply_covered_iff", T + "apply_cover_count", T + "apply_suppressed_le_accepted",
         T + "apply_left_spec", T + "ratchet_stale_iff", T + "ratchet_passes_iff",
         T + "ratchet_headroom", T + "ratchet_example")
# Every ratchet claim proved through `stale_spec`.
STALE = (T + "ratchet_stale_iff", T + "ratchet_passes_iff", T + "ratchet_example")
# Every ratchet claim proved through `count_errors_spec`.
COUNT = (T + "count_errors_counts", T + "regenerated_baseline_never_grows")
# Every ratchet claim proved through `increases_spec`.
INCREASES = (T + "increases_flags", T + "increases_none_iff",
             T + "regenerated_baseline_never_grows", T + "increase_example")

RATCHET_MUTANTS = (
    # ratchet: warnings covered by the baseline
    Mutant("warnings-covered", "ratchet.rs",
           "    if !finding.error {\n        return false;\n    }\n    match left.get_mut",
           "    match left.get_mut",
           APPLY),
    # ratchet: an entry with nothing left still covers (and never runs out)
    Mutant("headroom-ignored", "ratchet.rs",
           "        Some(slot) if *slot > 0 => {",
           "        Some(slot) if *slot >= 0 => {",
           APPLY),
    # ratchet: covering a finding does not use up the entry
    Mutant("cover-not-consumed", "ratchet.rs",
           "            *slot = slot.saturating_sub(1);\n            true",
           "            true",
           APPLY),
    # ratchet: covered findings get no flag, so the flags no longer line up
    # with the findings (the only mutant that breaks R-conserve)
    Mutant("covered-flag-dropped", "ratchet.rs",
           "        let hit = take_at(&mut left, findings, i);\n        covered.push(hit);",
           "        let hit = take_at(&mut left, findings, i);\n        if !hit {\n            covered.push(hit);\n        }",
           (T + "apply_conserves",) + APPLY),
    # ratchet: an entry with one finding to spare is not stale
    Mutant("stale-needs-two", "ratchet.rs",
           "        if count_at(left, k) > 0 {\n            keys.push(k);",
           "        if count_at(left, k) > 1 {\n            keys.push(k);",
           STALE),
    # ratchet: a new baseline counts warnings too
    Mutant("warnings-counted", "ratchet.rs",
           "    if finding.error\n        && let Some(slot) = counts.get_mut(finding.key)",
           "    if let Some(slot) = counts.get_mut(finding.key)",
           COUNT),
    # ratchet: an entry that stays the same counts as growth
    Mutant("equal-is-growth", "ratchet.rs",
           "        Some(entry) => count_at(old, entry.key) < entry.count,",
           "        Some(entry) => count_at(old, entry.key) <= entry.count,",
           INCREASES),
    # ratchet: a key the old baseline lacks counts as accepting one finding,
    # so a new entry of count 1 is not reported as growth
    Mutant("missing-key-accepts-one", "ratchet.rs",
           "        Some(count) => *count,\n        None => 0,",
           "        Some(count) => *count,\n        None => 1,",
           STALE + INCREASES),
)

# Every rule-table claim: the examples are proved through `validate_ok_iff`.
TABLE = (T + "validate_ok_iff", T + "validate_examples")

TABLE_MUTANTS = (
    # table: two rules may share an ID
    Mutant("duplicate-ids-accepted", "table.rs",
           "    if let Some((_, rule)) = first_duplicate(ids) {",
           "    if let Some((_, rule)) = None::<(usize, usize)> {",
           TABLE),
    # table: a lint may be owned twice when no ID repeats
    Mutant("duplicate-lints-accepted", "table.rs",
           "    if let Some((first, second)) = lint {\n        return Some(Invalid::DuplicateLint(first, second));\n    }\n",
           "",
           TABLE),
    # table: an API ban may name a rule that does not exist
    Mutant("unknown-api-rule-accepted", "table.rs",
           "    if let Some(api) = first_missing(ids, api_rules) {\n        return Err(Invalid::UnknownRule(api));\n    }\n",
           "",
           TABLE),
    # table: a required ID may be missing (a table without TAU-R001 passes)
    Mutant("required-id-missing-accepted", "table.rs",
           "        Some(id) => Err(Invalid::MissingRule(id)),\n        None => Ok(()),",
           "        Some(_) | None => Ok(()),",
           TABLE),
    # table: the search stops one position short, so the last rule ID is
    # never found and an adjacent repeat is never seen
    Mutant("search-stops-short", "table.rs",
           "    while i < end {",
           "    while i.saturating_add(1) < end {",
           TABLE),
)

# `standing` calls `subsumes`, so a mutant of `subsumes` also breaks these.
STANDING = (T + "standing_spec", T + "owed_iff", T + "credit_spec")

SUBSUME_MUTANTS = (
    # subsume: a proof recorded for another source still silences the lint
    Mutant("stale-proof-subsumes", "subsume.rs",
           "    kernel && kind && listed && proved && fresh",
           "    kernel && kind && listed && proved",
           (T + "subsumes_spec", T + "stale_proof_never_subsumes", T + "credit_examples") + STANDING),
    # subsume: core crates are subsumed too
    Mutant("core-subsumed", "subsume.rs",
           "        Tier::Core | Tier::Edge => false,\n    };\n    kernel",
           "        Tier::Core => true,\n        Tier::Edge => false,\n    };\n    kernel",
           (T + "subsumes_spec", T + "subsumes_only_in_kernel") + STANDING),
    # subsume: every rule is subsumed, not only arithmetic and indexing
    Mutant("any-finding-subsumed", "subsume.rs",
           "        Finding::Other => false,",
           "        Finding::Other => true,",
           (T + "subsumes_spec", T + "subsumes_only_arithmetic_and_indexing") + STANDING),
    # subsume: an unlisted rule is subsumed
    Mutant("unlisted-rule-subsumed", "subsume.rs",
           "    kernel && kind && listed && proved && fresh",
           "    kernel && kind && proved && fresh",
           (T + "subsumes_spec", T + "unproved_never_owed") + STANDING),
)

STANDING_MUTANTS = (
    # standing: a site whose claim is not proved is owed
    Mutant("owed-without-proved", "subsume.rs",
           "    } else if subsumes(tier, finding, listed, proved, true) {",
           "    } else if subsumes(tier, finding, listed, true, true) {",
           STANDING + (T + "unproved_never_owed", T + "none_never_credits")),
    # standing: a site whose claim does not list the rule is owed
    Mutant("owed-without-listed", "subsume.rs",
           "    } else if subsumes(tier, finding, listed, proved, true) {",
           "    } else if subsumes(tier, finding, true, proved, true) {",
           STANDING + (T + "unproved_never_owed",)),
    # standing: a site outside a kernel crate is owed
    Mutant("owed-outside-kernel", "subsume.rs",
           "    } else if subsumes(tier, finding, listed, proved, true) {",
           "    } else if subsumes(Tier::Kernel, finding, listed, proved, true) {",
           STANDING),
    # standing: a site with a fresh record is owed (checked before subsumed)
    Mutant("owed-when-fresh", "subsume.rs",
           "    if subsumes(tier, finding, listed, proved, fresh) {\n"
           "        Standing::Subsumed\n"
           "    } else if subsumes(tier, finding, listed, proved, true) {\n"
           "        Standing::Owed\n",
           "    if subsumes(tier, finding, listed, proved, true) {\n"
           "        Standing::Owed\n"
           "    } else if subsumes(tier, finding, listed, proved, fresh) {\n"
           "        Standing::Subsumed\n",
           STANDING + (T + "standing_subsumed_iff_subsumes", T + "owed_never_subsumed", T + "credit_examples")),
    # standing: an owed site is reported as subsumed
    Mutant("owed-is-subsumed", "subsume.rs",
           "        Standing::Owed\n",
           "        Standing::Subsumed\n",
           # `owed_never_subsumed` holds vacuously: no site is owed any more.
           STANDING + (T + "standing_subsumed_iff_subsumes", T + "credit_examples")),
    # any_stale: a stale record is reported only when every claim is stale
    Mutant("stale-needs-all", "subsume.rs",
           "    let mut stale = false;\n"
           "    let mut i: usize = 0;\n"
           "    while i < fresh.len() {\n"
           "        if let Some(f) = fresh.get(i) {\n"
           "            stale = stale || !*f;",
           "    let mut stale = true;\n"
           "    let mut i: usize = 0;\n"
           "    while i < fresh.len() {\n"
           "        if let Some(f) = fresh.get(i) {\n"
           "            stale = stale && !*f;",
           (T + "any_stale_iff",)),
)

# RFC 2026-11-30 (subsumption under the allocation bound). The expected
# sets are measured with `cargo tauten proofs try`; where they differ from
# the RFC's predictions the RFC's decision log says why.
ALLOC_MUTANTS = (
    # total_ok: a theorem with another hypothesis is accepted as `total`
    Mutant("other-shape-is-total", "outcome.rs",
           "            Shape::Other => false,",
           "            Shape::Other => assumes && admitted,",
           (T + "total_ok_spec", T + "unnamed_hypothesis_never_total")),
    # total_ok: assumption instances are accepted on the claim's say-so alone
    Mutant("under-without-admitted", "outcome.rs",
           "            Shape::TotalUnder => assumes && admitted,",
           "            Shape::TotalUnder => assumes,",
           (T + "total_ok_spec", T + "under_needs_admitted")),
    # total_ok: assumption instances are accepted without a declared assumption
    Mutant("under-without-assumes", "outcome.rs",
           "            Shape::TotalUnder => assumes && admitted,",
           "            Shape::TotalUnder => admitted,",
           (T + "total_ok_spec", T + "under_needs_admitted")),
    # total_ok: an unconditional total theorem is refused
    Mutant("total-shape-refused", "outcome.rs",
           "            Shape::Total => true,",
           "            Shape::Total => false,",
           (T + "total_ok_spec", T + "total_ok_undeclared_and_total")),
    # total_ok: a claim without a `total` theorem is refused
    Mutant("declared-undeclared-refused", "outcome.rs",
           "    if !declared {\n        true\n",
           "    if !declared {\n        false\n",
           (T + "total_ok_spec", T + "total_ok_undeclared_and_total")),
    # ground: an assumption that is not admitted still grounds
    Mutant("unadmitted-grounds", "subsume.rs",
           "            if total && admitted {",
           "            if total {",
           (T + "ground_spec", T + "assumed_iff", T + "unadmitted_never_grounds")),
    # ground: a claim proved under assumptions grounds unconditionally
    Mutant("assumed-is-unconditional", "subsume.rs",
           "            if total && admitted {\n                Ground::Assumed",
           "            if total && admitted {\n                Ground::Unconditional",
           (T + "ground_spec", T + "unconditional_iff", T + "assumed_iff")),
    # ground: a claim proved about a model grounds like a proved one
    Mutant("model-proved-grounds", "subsume.rs",
           "        Badge::Proved => {\n            if total {",
           "        Badge::Proved | Badge::ModelProved => {\n            if total {",
           (T + "ground_spec", T + "unconditional_iff")),
    # credit: a site subsumed under an assumption is reported as plain
    Mutant("under-reported-plain", "subsume.rs",
           "            Ground::Assumed => Credit::SubsumedUnder,",
           "            Ground::Assumed => Credit::Subsumed,",
           (T + "credit_spec", T + "assumed_never_plain", T + "credit_examples")),
    # credit: a site with no ground is credited as proved
    Mutant("none-credited", "subsume.rs",
           "        Ground::None => false,\n    };",
           "        Ground::None => true,\n    };",
           (T + "credit_spec", T + "none_never_credits", T + "credit_agrees_with_standing")),
    # credit: an assumed ground is not treated as proved (nothing is ever
    # credited under an assumption)
    Mutant("assumed-never-credited", "subsume.rs",
           "        Ground::Unconditional | Ground::Assumed => true,",
           "        Ground::Unconditional => true,\n        Ground::Assumed => false,",
           (T + "credit_spec", T + "credit_examples")),
)

STAMP = (T + "verify_spec", T + "current_iff")
STAMP_MUTANTS = (
    # stamp: the subject is not compared (the defect of #96)
    Mutant("stamp-ignores-subject", "stamp.rs",
           "    if minted.subject != now.subject {",
           "    if false && minted.subject != now.subject {",
           STAMP + (T + "other_subject_refused",)),
    # stamp: the incarnation is not compared
    Mutant("stamp-ignores-incarnation", "stamp.rs",
           "    } else if minted.incarnation != now.incarnation {",
           "    } else if false && minted.incarnation != now.incarnation {",
           STAMP + (T + "other_incarnation_refused",)),
    # stamp: the revision is not compared
    Mutant("stamp-ignores-revision", "stamp.rs",
           "    } else if minted.revision != now.revision {",
           "    } else if false && minted.revision != now.revision {",
           STAMP + (T + "stale_refused", T + "advanced_is_stale")),
    # stamp: an unchanged subject is refused
    Mutant("stamp-never-current", "stamp.rs",
           "    } else {\n        Verdict::Current\n    }",
           "    } else {\n        Verdict::Stale\n    }",
           STAMP + (T + "verify_refl",)),
    # advance: the counter wraps at the top instead of reporting exhaustion
    Mutant("advance-wraps", "stamp.rs",
           "    revision.checked_add(1)",
           "    Some(revision.wrapping_add(1))",
           (T + "advance_strict", T + "advance_none_iff", T + "advanced_is_stale")),
    # advance: the revision is not advanced
    Mutant("advance-stays", "stamp.rs",
           "    revision.checked_add(1)",
           "    Some(revision)",
           (T + "advance_strict", T + "advance_none_iff", T + "advanced_is_stale")),
)

# Every theorem proved from `seen_spec` (the extracted `seen` equals its
# model): any change of `seen` or of a helper it calls breaks all of them, so
# the measured set of each `seen` mutant is the same five (RFC decision log).
CAMPAIGN_SEEN = (T + "seen_spec", T + "seen_pass_iff", T + "seen_named_iff",
                 T + "rejects_never_pass", T + "infrastructure_never_decides")
CAMPAIGN_MUTANTS = (
    # campaign: a rejected case counts as a pass
    Mutant("campaign-reject-counts-as-pass", "campaign.rs",
           "                    Case::Pass => true,",
           "                    Case::Pass | Case::Reject => true,",
           CAMPAIGN_SEEN),
    # campaign: a campaign with no passing case passes
    Mutant("campaign-zero-cases-pass", "campaign.rs",
           "    } else {\n        Seen::Empty\n    }",
           "    } else {\n        Seen::Pass\n    }",
           CAMPAIGN_SEEN),
    # campaign: a timeout is not consulted
    Mutant("campaign-timeout-ignored", "campaign.rs",
           "    if has_timeout(cases) {",
           "    if false && has_timeout(cases) {",
           CAMPAIGN_SEEN),
    # campaign: another property's failure reads as the named one
    Mutant("campaign-other-property-named", "campaign.rs",
           "        Seen::FailOther\n",
           "        Seen::FailNamed\n",
           CAMPAIGN_SEEN),
    # campaign: a shrink candidate that fails another property is kept
    Mutant("campaign-shrink-keeps-other-property", "campaign.rs",
           "            if q == property {",
           "            if true || q == property {",
           (T + "keep_iff_same_property",)),
    # campaign: a shrink candidate that hit infrastructure is kept
    Mutant("campaign-shrink-keeps-infrastructure", "campaign.rs",
           "Case::Timeout | Case::ToolMissing | Case::Broken => Shrink::Abort,",
           "Case::Timeout | Case::ToolMissing | Case::Broken => Shrink::Keep,",
           (T + "keep_iff_same_property", T + "infrastructure_aborts")),
    # campaign: a set with no negative control is calibrated
    Mutant("campaign-no-negative-calibrated", "campaign.rs",
           "                    Expect::Fail => true,",
           "                    Expect::Fail => false,",
           (T + "calibrated_spec", T + "calibrated_iff_some_negative")),
)

PROVENANCE_ALL = (T + "meets_spec", T + "meets_full_iff", T + "meets_ship_iff",
                  T + "unknown_level_never_meets", T + "carried_never_full", T + "full_implies_ship")
PROVENANCE_MUTANTS = (
    # provenance: a carried result counts as observed
    Mutant("carried-meets-full", "provenance.rs",
           "                    Source::Observed => true,\n                    Source::Carried | Source::Unknown => false,",
           "                    Source::Observed | Source::Carried => true,\n                    Source::Unknown => false,",
           PROVENANCE_ALL),
    # provenance: a ship-level record meets full
    Mutant("ship-record-meets-full", "provenance.rs",
           "            Recorded::Full => all_observed(sources),\n            Recorded::Ship | Recorded::Unknown => false,",
           "            Recorded::Full | Recorded::Ship => all_observed(sources),\n            Recorded::Unknown => false,",
           PROVENANCE_ALL),
    # provenance: a record of unknown level meets ship
    Mutant("unknown-level-meets-ship", "provenance.rs",
           "            Recorded::Unknown => false,\n        },\n    }",
           "            Recorded::Unknown => none_unknown(sources),\n        },\n    }",
           PROVENANCE_ALL),
    # provenance: a result of unknown origin meets ship
    Mutant("unknown-result-meets-ship", "provenance.rs",
           "                    Source::Observed | Source::Carried => true,\n                    Source::Unknown => false,",
           "                    Source::Observed | Source::Carried | Source::Unknown => true,",
           PROVENANCE_ALL),
    # provenance: one observed result is enough for full
    Mutant("full-needs-any", "provenance.rs",
           "    let mut found = true;\n    let mut i: usize = 0;\n    while i < sources.len() {\n        if let Some(s) = sources.get(i) {\n            found = found\n                && match s {\n                    Source::Observed => true,",
           "    let mut found = false;\n    let mut i: usize = 0;\n    while i < sources.len() {\n        if let Some(s) = sources.get(i) {\n            found = found\n                || match s {\n                    Source::Observed => true,",
           PROVENANCE_ALL),
)

EFFECTS_MUTANTS = (
    # effects: a writable directory no longer grants writing
    Mutant("dir-not-write", "effects.rs",
           "        Source::Dir => (false, false, true, true, false),",
           "        Source::Dir => (false, false, true, false, false),",
           (T + "derive_spec", T + "f001_decision")),
    # effects: a read-only directory grants writing
    Mutant("readdir-writes", "effects.rs",
           "        Source::ReadDir => (false, false, true, false, false),",
           "        Source::ReadDir => (false, false, true, true, false),",
           (T + "derive_spec", T + "f001_decision")),
    # effects: a `Result` return no longer derives `fail`
    Mutant("fail-ignored", "effects.rs",
           "        fail: fallible,",
           "        fail: false,",
           (T + "derive_spec", T + "f001_decision")),
    # effects: a declared label nothing grants is accepted
    Mutant("agrees-ignores-extra", "effects.rs",
           "    is_empty(missing(declared, derived)) && is_empty(extra(declared, derived))",
           "    is_empty(missing(declared, derived))",
           (T + "agrees_spec", T + "f001_decision", T + "f001_examples", T + "verdict_spec", T + "f001_error_iff", T + "f001_silent_iff")),
    # effects: `missing` reports `net` the wrong way round
    Mutant("missing-net-swapped", "effects.rs",
           "        net: derived.net && !declared.net,",
           "        net: declared.net && !derived.net,",
           (T + "missing_spec", T + "extra_spec", T + "agrees_spec", T + "f001_decision",
            T + "f001_examples", T + "verdict_spec", T + "f001_error_iff", T + "f001_silent_iff")),
    # effects: an unclassified parameter type can block
    Mutant("unresolved-blocks", "effects.rs",
           "            } else if required && resolved {",
           "            } else if required {",
           (T + "verdict_spec", T + "f001_error_iff", T + "f001_silent_iff")),
    # effects: a missing declaration blocks even when effects are optional
    Mutant("undeclared-always-blocks", "effects.rs",
           """            if required {
                Verdict::Error
            } else {
                Verdict::Silent
            }""",
           """            Verdict::Error""",
           (T + "verdict_spec", T + "f001_error_iff", T + "f001_silent_iff")),
)

OUTCOME_MUTANTS = (
    # outcome: sources changing during the run no longer block "proved"
    Mutant("changed-ignored", "outcome.rs",
           "    } else if f.changed {\n        Outcome::Drift\n    } else {",
           "    } else if false {\n        Outcome::Drift\n    } else {",
           (T + "outcome_proved_iff", T + "outcome_examples")),
    # outcome: a surviving mutant is ignored
    Mutant("mutants-ignored", "outcome.rs",
           "    } else if !f.mutants {",
           "    } else if false {",
           (T + "outcome_proved_iff", T + "outcome_mutant_survived_iff")),
    # outcome: a stage that never reported counts as passed
    Mutant("absent-passes", "outcome.rs",
           "        Stage::Failed | Stage::Absent => false,",
           "        Stage::Failed => false,\n        Stage::Absent => true,",
           (T + "outcome_proved_iff", T + "outcome_tool_missing_iff",
            T + "outcome_mutant_survived_iff", T + "outcome_examples")),
)

SPAN_MUTANTS = (
    # span: a later span of equal width replaces the first
    Mutant("tie-takes-later", "span.rs",
           "        Some(current) if width(*current) <= width(*candidate) => best,",
           "        Some(current) if width(*current) < width(*candidate) => best,",
           (T + "innermost_spec",)),
    # span: the widest covering span wins
    Mutant("widest-wins", "span.rs",
           "        Some(current) if width(*current) <= width(*candidate) => best,",
           "        Some(current) if width(*current) >= width(*candidate) => best,",
           (T + "innermost_spec",)),
    # span: the first span is never considered
    Mutant("skips-first-span", "span.rs",
           "    let mut i: usize = 0;",
           "    let mut i: usize = 1;",
           (T + "innermost_spec",)),
    # span: a span ending before the line still covers it
    Mutant("covers-ignores-end", "span.rs",
           "    lines.0 <= line && line <= lines.1",
           "    lines.0 <= line",
           (T + "innermost_spec",)),
)

CONTROL_MUTANTS = (
    # outcome: a claim's mutants are not consulted from a run
    Mutant("of-run-mutants-ignored", "outcome.rs",
           "        mutants: admit(mutants, mutant_results),",
           "        mutants: true,",
           (T + "of_run_proved_iff",)),
    # control: any broken theorem counts as the named reason
    Mutant("named-any-broken", "control.rs",
           "            found = found || member(broken, *x);",
           "            found = found || !broken.is_empty();",
           (T + "named_iff",)),
    # control: a negative control that timed out counts as killed
    Mutant("timeout-counts-as-kill", "control.rs",
           "        (Expect::Pass, Seen::Pass) | (Expect::Fail, Seen::FailNamed) => true,",
           "        (Expect::Pass, Seen::Pass) | (Expect::Fail, Seen::FailNamed) => true,\n        (Expect::Fail, Seen::Timeout) => true,",
           (T + "control_ok_spec", T + "admit_spec", T + "admit_ok_iff", T + "admit_infrastructure_refused", T + "of_run_proved_iff")),
    # control: a negative control that failed for another reason counts
    Mutant("unnamed-failure-accepted", "control.rs",
           "        (Expect::Pass, Seen::Pass) | (Expect::Fail, Seen::FailNamed) => true,",
           "        (Expect::Pass, Seen::Pass) | (Expect::Fail, Seen::FailNamed) => true,\n        (Expect::Fail, Seen::FailOther) => true,",
           (T + "control_ok_spec", T + "admit_spec", T + "admit_ok_iff", T + "admit_infrastructure_refused", T + "of_run_proved_iff")),
    # control: a control observed twice is accepted
    Mutant("duplicate-accepted", "control.rs",
           "count_id(observed, o.id) == 1",
           "count_id(observed, o.id) >= 1",
           (T + "admit_spec", T + "admit_ok_iff", T + "admit_infrastructure_refused", T + "of_run_proved_iff")),
    # control: an empty inventory is admitted
    Mutant("empty-inventory-accepted", "control.rs",
           "    !required.is_empty() && observations_ok(required, observed)",
           "    observations_ok(required, observed)",
           (T + "admit_spec", T + "admit_ok_iff", T + "admit_infrastructure_refused", T + "of_run_proved_iff")),
    # control: a required control that was never observed is accepted
    Mutant("missing-observation-accepted", "control.rs",
           "            ok = ok && met(observed, c.id, c.expect);",
           "            ok = ok && (met(observed, c.id, c.expect) || count_id(observed, c.id) == 0);",
           (T + "admit_spec", T + "admit_ok_iff", T + "admit_infrastructure_refused", T + "of_run_proved_iff")),
    # control: an observation of a control nobody required is accepted
    Mutant("unexpected-accepted", "control.rs",
           "            ok = ok && count_id(observed, o.id) == 1 && required_id(required, o.id);",
           "            ok = ok && count_id(observed, o.id) == 1;",
           (T + "admit_spec", T + "admit_ok_iff", T + "admit_infrastructure_refused", T + "of_run_proved_iff")),
)

BINDING_MUTANTS = (
    # binding: the last byte is never compared
    Mutant("last-byte-ignored", "binding.rs",
           "    while i < a.len() {\n        if let (Some(x), Some(y))",
           "    while i < a.len().saturating_sub(1) {\n        if let (Some(x), Some(y))",
           (T + "same_bytes_spec", T + "contains_bytes_spec") + (T + "fresh_iff", T + "missing_key_never_fresh", T + "extra_key_never_fresh", T + "changed_never_fresh")),
    # binding: byte strings of different lengths can compare equal
    Mutant("length-ignored", "binding.rs",
           "    if a.len() != b.len() {\n        return false;\n    }",
           "",
           (T + "same_bytes_spec", T + "contains_bytes_spec") + (T + "fresh_iff", T + "missing_key_never_fresh", T + "extra_key_never_fresh", T + "changed_never_fresh")),
    # binding: a current input the record does not mention is accepted
    Mutant("missing-key-accepted", "binding.rs",
           "            ok = ok && has_key(recorded, c.key) && agrees(recorded, c.key, &c.bytes);",
           "            ok = ok && agrees(recorded, c.key, &c.bytes);",
           (T + "fresh_iff", T + "missing_key_never_fresh", T + "extra_key_never_fresh", T + "changed_never_fresh")),
    # binding: a recorded input that no longer exists is accepted
    Mutant("extra-key-accepted", "binding.rs",
           "    covered(recorded, current) && present(recorded, current)",
           "    covered(recorded, current)",
           (T + "fresh_iff", T + "missing_key_never_fresh", T + "extra_key_never_fresh", T + "changed_never_fresh")),
    # binding: only the length of a changed input is compared
    Mutant("changed-accepted", "binding.rs",
           "            ok = ok && (b.key != key || same_bytes(&b.bytes, bytes));",
           "            ok = ok && (b.key != key || b.bytes.len() == bytes.len());",
           (T + "fresh_iff", T + "missing_key_never_fresh", T + "extra_key_never_fresh", T + "changed_never_fresh")),
    # binding: only the last entry is compared (A10, #14)
    Mutant("contains-last-only", "binding.rs",
           "            found = found || same_bytes(x, item);",
           "            found = same_bytes(x, item);",
           (T + "contains_bytes_spec",)),
    # budget: an overdraft saturates to zero instead of being refused (A10)
    Mutant("charge-saturates", "budget.rs",
           "    left.checked_sub(cost)",
           "    Some(left.saturating_sub(cost))",
           (T + "charge_spec", T + "charges_never_exceed_initial")),
    # budget: a repeated charge is charged only once (A10)
    Mutant("repeat-charged-once", "budget.rs",
           "        Some(total) => left.checked_sub(total),",
           "        Some(_) => left.checked_sub(cost),",
           (T + "charge_repeated_no_overflow",)),
    # version: one version newer than the newest supported is admitted (A10)
    Mutant("newer-admitted", "version.rs",
           "            if v > newest {",
           "            if v > newest.saturating_add(1) {",
           (T + "version_admit_total", T + "version_admit_spec", T + "never_admits_newer")),
    # version: a file without a version is admitted (A10)
    Mutant("absent-admitted", "version.rs",
           "        None => Admission::Absent,",
           "        None => Admission::Admitted,",
           (T + "version_admit_spec", T + "absent_is_invalid")),
)

REGISTRY = (T + "kept_spec", T + "conserves_spec", T + "conserves_iff", T + "conserves_refl", T + "amendment_is_explicit")
REGISTRY_MUTANTS = (
    # registry: an entry missing from the new list counts as kept
    Mutant("removal-accepted", "registry.rs",
           "    let mut found = false;\n    let mut i: usize = 0;\n    while i < list.len() {\n        if let Some(e) = list.get(i) {\n            found = found || (e.id == id",
           "    let mut found = true;\n    let mut i: usize = 0;\n    while i < list.len() {\n        if let Some(e) = list.get(i) {\n            found = found || (e.id == id",
           REGISTRY),
    # registry: a weaker entry counts as kept
    Mutant("lowering-accepted", "registry.rs",
           "found = found || (e.id == id && strength <= e.strength);",
           "found = found || e.id == id;",
           REGISTRY),
    # registry: any amendment excuses every entry, named or not
    Mutant("amendment-not-required", "registry.rs",
           "ok = ok && (member(amended, o.id) || kept(new, o.id, o.strength));",
           "ok = ok && (!amended.is_empty() || kept(new, o.id, o.strength));",
           REGISTRY[1:]),
)

ASSUMPTION = (T + "assumptions_ok_iff", T + "undeclared_assumption_refused", T + "unused_assumption_refused", T + "unwitnessed_refused")
ASSUMPTION_MUTANTS = (
    # assumption: a hypothesis the claim does not declare is accepted
    Mutant("undeclared-accepted", "assumption.rs",
           "conserves(declared, derived, &[]) && conserves(derived, declared, &[])",
           "conserves(declared, derived, &[])",
           ASSUMPTION),
    # assumption: a declared assumption no theorem uses is accepted
    Mutant("unused-accepted", "assumption.rs",
           "conserves(declared, derived, &[]) && conserves(derived, declared, &[])",
           "conserves(derived, declared, &[])",
           ASSUMPTION),
    # assumption: assumptions without a witness are accepted
    Mutant("witness-not-required", "assumption.rs",
           "same && (declared.is_empty() || conserves(declared, established, &[]))",
           "same",
           ASSUMPTION),
)

HARDENING_MUTANTS = (
    # manifest: a setting tauten could not read counts as set
    Mutant("unparsed-is-clean", "manifest.rs",
           "        Fact::Yes => false,\n        Fact::No | Fact::Unparsed => required,",
           "        Fact::Yes | Fact::Unparsed => false,\n        Fact::No => required,",
           (T + "hardening_iff", T + "unparsed_never_clean")),
    # manifest: a rule that is not required still reports
    Mutant("not-required-still-fires", "manifest.rs",
           "        Fact::No | Fact::Unparsed => required,",
           "        Fact::No | Fact::Unparsed => true,",
           (T + "hardening_iff", T + "unparsed_never_clean")),
)

RULE_MUTANTS = (
    # rule: an incomplete rule blocks at a deny level
    Mutant("incomplete-can-block", "rule.rs",
           "    } else {\n        Severity::Warning\n    }",
           "    } else {\n        severity(level, fallback)\n    }",
           (T + "incomplete_never_error",)),
    # rule: an input the rule could not read counts as clean
    Mutant("unparsed-input-is-clean", "rule.rs",
           "        Input::Unparsed => false,",
           "        Input::Unparsed => true,",
           (T + "unparsed_not_clean", T + "clean_spec")),
    # rule: a complete blocking rule without a reject fixture passes
    Mutant("fixtureless-rule-valid", "rule.rs",
           "ok = ok && (!r.complete || !r.blocks || r.fixture);",
           "ok = ok && (!r.complete || !r.blocks || r.fixture || r.blocks);",
           (T + "fixtures_ok_spec", T + "fixtures_ok_iff")),
    # rule: a workspace-scope rule runs under a package selection
    Mutant("workspace-rule-runs-under-selection", "rule.rs",
           "            Scope::Workspace => Ran::NotRun,",
           "            Scope::Workspace => Ran::Ran,",
           (T + "ran_spec", T + "workspace_rule_not_run_under_selection")),
    # rule: a crate that was not selected still runs
    Mutant("unselected-runs", "rule.rs",
           "                if selected {\n                    Ran::Ran",
           "                if selected || true {\n                    Ran::Ran",
           (T + "ran_spec", T + "unselected_crate_not_run")),
    # rule: the whole-workspace flag is ignored
    Mutant("selection-default", "rule.rs",
           "    if whole_workspace {\n        Ran::Ran",
           "    if false {\n        Ran::Ran",
           (T + "ran_spec", T + "whole_workspace_runs_all")),
)

BADGE_MUTANTS = (
    # badge: a claim with assumptions shows as proved outright
    Mutant("assumptions-ignored", "badge.rs",
           "            if assumes {\n                Badge::ProvedUnder",
           "            if false {\n                Badge::ProvedUnder",
           (T + "badge_spec", T + "badge_proved_iff", T + "badge_proved_under_iff")),
    # badge: a stale claim keeps its badge
    Mutant("stale-shows-proved", "badge.rs",
           "    if !fresh {\n        return Badge::Pending;",
           "    if false {\n        return Badge::Pending;",
           (T + "badge_spec", T + "badge_proved_iff", T + "badge_proved_under_iff")),
    # badge: a bounded search shows as a proof
    Mutant("bounded-shows-proved", "badge.rs",
           "        (Method::Bounded, Relation::Extracted | Relation::ModelOnly) => Badge::Bounded,",
           "        (Method::Bounded, Relation::Extracted | Relation::ModelOnly) => Badge::Proved,",
           (T + "badge_spec", T + "badge_proved_iff", T + "badge_proved_under_iff")),
    # badge: a theorem about a model shows as proved about the code
    Mutant("model-shows-proved", "badge.rs",
           "        (Method::Lean, Relation::ModelOnly) => Badge::ModelProved,",
           "        (Method::Lean, Relation::ModelOnly) => Badge::Proved,",
           (T + "badge_spec", T + "badge_proved_iff", T + "badge_proved_under_iff")),
)

MUTANTS = (
    # tiers: a tier may depend on its own tier; `<` refuses same-tier edges
    Mutant("same-tier-refused", "tiers.rs",
           "    rank(dep) <= rank(of)",
           "    rank(dep) < rank(of)",
           (T + "may_depend_on_spec", T + "may_depend_on_refl", T + "may_depend_on_total",
            T + "kernel_depends_only_on_kernel")),
    # tiers: one step outward allowed, so kernel -> core -> edge chains but
    # kernel -/-> edge: the relation stops being transitive
    Mutant("one-step-outward", "tiers.rs",
           "    rank(dep) <= rank(of)",
           "    rank(dep) <= rank(of)\n        || (rank(of) == 0 && rank(dep) == 1)\n        || (rank(of) == 1 && rank(dep) == 2)",
           (T + "may_depend_on_spec", T + "may_depend_on_trans", T + "may_depend_on_antisymm",
            T + "kernel_depends_only_on_kernel")),
    # tiers: core and edge swapped. Still a total order, so only the
    # statements that pin the intended order notice.
    Mutant("core-edge-swapped", "tiers.rs",
           "        Tier::Core => 1,\n        Tier::Edge => 2,",
           "        Tier::Core => 2,\n        Tier::Edge => 1,",
           (T + "rank_spec", T + "may_depend_on_spec")),
    # tiers: kernel and core share a rank, so a kernel crate may depend on core
    Mutant("kernel-ranks-as-core", "tiers.rs",
           "        Tier::Kernel => 0,",
           "        Tier::Kernel => 1,",
           (T + "rank_spec", T + "may_depend_on_spec", T + "may_depend_on_antisymm",
            T + "kernel_depends_only_on_kernel")),
    # severity: warn blocks
    Mutant("warn-blocks", "severity.rs",
           "        Level::Warn => false,",
           "        Level::Warn => true,",
           (T + "is_blocking_spec", T + "severity_spec", T + "exception_spec")),
    # severity: no level means error, ignoring the compiler's own severity
    Mutant("no-level-is-error", "severity.rs",
           "        None => fallback,",
           "        None => Severity::Error,",
           (T + "severity_spec",)),
    # exceptions: the kernel clause dropped, so kernel crates excuse levelled rules
    Mutant("kernel-excuses", "exception.rs",
           "            Tier::Kernel => false,",
           "            Tier::Kernel => true,",
           (T + "permitted_spec", T + "exception_spec", T + "kernel_never_excuses_levelled_rule")),
    # exceptions: the rule's `exceptions = false` ignored
    Mutant("rule-flag-ignored", "exception.rs",
           "    if !rule_allows {\n        return false;\n    }\n",
           "",
           (T + "permitted_spec", T + "exception_spec", T + "no_exceptions_never_excused")),
    # exceptions: any crate-wide exception reported, blocking or not
    Mutant("crate-wide-any", "exception.rs",
           "    if crate_wide && blocking {",
           "    if crate_wide || blocking {",
           (T + "exception_spec",)),
    # exception groups: a conditional exception accepted in a kernel crate
    Mutant("conditional-allowed", "exception.rs",
           "    if form.conditional && kernel {",
           "    if form.conditional && kernel && false {",
           (T + "decide_spec", T + "conditional_never_allowed_in_kernel", T + "group_never_weaker", T + "decide_single")),
    # exception groups: an exception covering more than one rule (a group) is allowed
    Mutant("group-allowed", "exception.rs",
           "    while i < covered.len() {\n        if let Some(c) = covered.get(i) {\n            acc = worse(",
           "    while i < covered.len() && covered.len() == 1 {\n        if let Some(c) = covered.get(i) {\n            acc = worse(",
           (T + "worst_spec", T + "decide_spec", T + "group_never_weaker", T + "decide_single")),
    # TAU-X003: the tier's levels ignored, any weakening entry reported
    Mutant("loosens-ignores-level", "exception.rs",
           "            found = found || is_blocking(*l);",
           "            found = true;",
           (T + "loosens_spec", T + "x003_iff")),
    # TAU-X003: `expect` in a manifest not counted as weakening
    Mutant("expect-not-weakening", "exception.rs",
           "        Setting::Allow | Setting::Warn | Setting::Expect => true,\n        Setting::Deny | Setting::Forbid => false,",
           "        Setting::Allow | Setting::Warn => true,\n        Setting::Expect | Setting::Deny | Setting::Forbid => false,",
           (T + "weakens_spec", T + "loosens_spec", T + "x003_iff")),
    # layout: an unknown tier accepted as declared
    Mutant("unknown-tier-accepted", "layout.rs",
           "        Declared::Known(_) => false,\n        Declared::Unknown | Declared::Missing => true,",
           "        Declared::Known(_) | Declared::Unknown => false,\n        Declared::Missing => true,",
           (T + "t001_iff",)),
    # layout: a declared dependency list inverted
    Mutant("allowlist-inverted", "layout.rs",
           "        DepList::Declared => !member(allowed, dep),",
           "        DepList::Declared => member(allowed, dep),",
           (T + "t003_iff", T + "declared_list_closed_in_every_tier", T + "kernel_absent_is_empty_list")),
    # layout: a declared list holds only in the kernel tier (0.6.0)
    Mutant("declared-list-ignored-outside-kernel", "layout.rs",
           "        DepList::Declared => !member(allowed, dep),",
           "        DepList::Declared => match tier {\n            Tier::Kernel => !member(allowed, dep),\n            Tier::Core | Tier::Edge => false,\n        },",
           (T + "t003_iff", T + "declared_list_closed_in_every_tier")),
    # layout: a kernel crate with no list may depend on anything
    Mutant("absent-kernel-open", "layout.rs",
           "            Tier::Kernel => true,\n            Tier::Core | Tier::Edge => false,",
           "            Tier::Kernel => false,\n            Tier::Core | Tier::Edge => false,",
           (T + "t003_iff", T + "kernel_absent_is_empty_list")),
    # layout: no list closes every crate
    Mutant("absent-closed-everywhere", "layout.rs",
           "            Tier::Kernel => true,\n            Tier::Core | Tier::Edge => false,",
           "            Tier::Kernel => true,\n            Tier::Core | Tier::Edge => true,",
           (T + "t003_iff", T + "absent_list_open_outside_kernel")),
    # layout: a list that was not understood treated as no list
    Mutant("unparsed-list-is-absent", "layout.rs",
           "        DepList::Absent => match tier {\n            Tier::Kernel => true,\n            Tier::Core | Tier::Edge => false,\n        },\n        DepList::Unparsed => true,",
           "        DepList::Absent | DepList::Unparsed => match tier {\n            Tier::Kernel => true,\n            Tier::Core | Tier::Edge => false,\n        },",
           (T + "t003_iff", T + "unparsed_list_never_clean")),
    # layout: a declaration that was not understood is clean
    Mutant("unparsed-declaration-clean", "layout.rs",
           "        DepList::Absent | DepList::Declared => false,\n        DepList::Unparsed => true,",
           "        DepList::Absent | DepList::Declared | DepList::Unparsed => false,",
           (T + "t003_declared_iff", T + "unparsed_list_never_clean")),
    # layout: a conditional `no_std` counts as `no_std`
    Mutant("conditional-counts-as-no-std", "layout.rs",
           "            NoStd::Unconditional | NoStd::NotTest => false,\n            NoStd::Conditional | NoStd::Absent | NoStd::Unparsed => true,",
           "            NoStd::Unconditional | NoStd::NotTest | NoStd::Conditional => false,\n            NoStd::Absent | NoStd::Unparsed => true,",
           (T + "k003_iff", T + "conditional_no_std_is_finding")),
    # layout: a crate root that did not parse counts as `no_std`
    Mutant("unparsed-root-clean", "layout.rs",
           "            NoStd::Unconditional | NoStd::NotTest => false,\n            NoStd::Conditional | NoStd::Absent | NoStd::Unparsed => true,",
           "            NoStd::Unconditional | NoStd::NotTest | NoStd::Unparsed => false,\n            NoStd::Conditional | NoStd::Absent => true,",
           (T + "k003_iff", T + "unparsed_root_is_finding")),
    # compiler: summary lines kept as findings
    Mutant("summary-kept", "compiler.rs",
           "    reported && !summary && (tiered || blocking)",
           "    reported && (tiered || blocking)",
           (T + "kept_iff",)),
    # compiler: an untiered crate's warnings kept
    Mutant("untiered-warning-kept", "compiler.rs",
           "    reported && !summary && (tiered || blocking)",
           "    reported && !summary",
           (T + "kept_iff",)),
    # compiler: the test flag inverted, so test-only exemptions apply to libraries
    Mutant("test-flag-inverted", "compiler.rs",
           "        Some(_) => in_tests || !test,",
           "        Some(_) => in_tests || test,",
           (T + "applies_spec",)),
    # compiler: a warning fails the check
    Mutant("warning-fails", "compiler.rs",
           "                    Severity::Warning => true,",
           "                    Severity::Warning => false,",
           (T + "passes_spec", T + "check_passes_iff", T + "warnings_never_fail")),
    # inherit: the locked version is not compared
    Mutant("inherit-ignores-version", "badge.rs",
           "    if version_matches && recorded {",
           "    if recorded {",
           (T + "inherit_spec", T + "inherit_needs_version_and_record", T + "inherited_badge_le")),
    # inherit: an inherited claim shows as proved whatever it inherits
    Mutant("inherit-strengthens", "badge.rs",
           "    if version_matches && recorded {\n        inherited",
           "    if version_matches && recorded {\n        Badge::Proved",
           (T + "inherit_spec", T + "inherited_badge_le")),
    # layers: a crate may not use its own layer
    Mutant("layer-strict", "layer.rs",
           "    dep <= of",
           "    dep < of",
           (T + "may_use_spec", T + "may_use_refl", T + "may_use_total", T + "layer_finding_iff")),
    # layers: the order inverted
    Mutant("layer-inverted", "layer.rs",
           "        (Layer::Known(a), Layer::Known(b)) => !may_use(a, b),",
           "        (Layer::Known(a), Layer::Known(b)) => may_use(a, b),",
           (T + "layer_finding_iff",)),
    # layers: an unknown declaration is clean
    Mutant("unknown-layer-clean", "layer.rs",
           "        (Layer::Unknown | Layer::Missing, _) | (_, Layer::Unknown | Layer::Missing) => true,",
           "        (Layer::Unknown | Layer::Missing, _) | (_, Layer::Unknown | Layer::Missing) => false,",
           (T + "layer_finding_iff", T + "unknown_layer_is_finding")),
) + RATCHET_MUTANTS + TABLE_MUTANTS + SUBSUME_MUTANTS + STANDING_MUTANTS + ALLOC_MUTANTS + STAMP_MUTANTS + CAMPAIGN_MUTANTS + PROVENANCE_MUTANTS + EFFECTS_MUTANTS + OUTCOME_MUTANTS + SPAN_MUTANTS + CONTROL_MUTANTS + BINDING_MUTANTS + BADGE_MUTANTS + REGISTRY_MUTANTS + ASSUMPTION_MUTANTS + HARDENING_MUTANTS + RULE_MUTANTS

I = "Tauten.Instances."
REFINED_TYPES = ("percent", "port", "offset", "count")
# Every refined claim proved through a `*_try_new_shape` theorem.
REFINED_SHAPE = tuple(I + f"{ty}_{claim}" for ty in REFINED_TYPES
                      for claim in ("try_new_shape", "try_new_ok_iff", "try_new_sound",
                                    "try_new_err_iff", "boundaries"))
TRY_FROM = tuple(I + f"{ty}_try_from_spec" for ty in REFINED_TYPES)
# Every contract claim proved through `deposit_shape`, `withdraw_shape`,
# `scale_shape` or `share_shape` (`contract_examples` uses the first three).
DEPOSIT = tuple(I + c for c in ("deposit_shape", "deposit_requires_iff", "deposit_never_ensures",
                                "deposit_ok", "deposit_overflow"))
WITHDRAW = tuple(I + c for c in ("withdraw_shape", "withdraw_requires_iff",
                                 "withdraw_requires_keeps_balance", "withdraw_never_ensures",
                                 "withdraw_ok", "withdraw_insufficient"))
SCALE = tuple(I + c for c in ("scale_shape", "scale_requires_iff", "scale_ensures_iff",
                              "scale_ok", "scale_overflow"))
SHARE = tuple(I + c for c in ("share_shape", "share_requires_skips_body", "share_requires_iff",
                              "share_ok"))
EXAMPLES = (I + "contract_examples",)
BODY = ('            #[allow(clippy::redundant_closure_call, reason = "the body runs in a closure '
        'so `return` stays local")]\n'
        '            let __tauten_result: #ret = (|| -> #ret #body)();\n')

MACRO_MUTANTS = (
    # stamped evidence: the generated mint records a constant subject, so a
    # stamp carries no identity (#96)
    Mutant("subject-not-minted", "lib.rs",
           "                    <#subject as ::tauten::origin::Marked>::mark(subject),",
           "                    ::tauten::origin::Mark { subject: 0, ..<#subject as ::tauten::origin::Marked>::mark(subject) },",
           (I + "check_mark", I + "other_subject_refused", I + "other_incarnation_refused"), crate="macros"),
    # refined: the check inverted, so try_new accepts exactly the invalid values
    Mutant("refined-check-inverted", "lib.rs",
           "if ::tauten::contract::holds(&value, #predicate) {",
           "if !::tauten::contract::holds(&value, #predicate) {",
           REFINED_SHAPE, crate="macros"),
    # refined: TryFrom wraps the raw value without the check
    Mutant("try-from-unchecked", "lib.rs",
           "                    Self::try_new(value)\n",
           "                    ::core::result::Result::Ok(Self(value))\n",
           TRY_FROM, crate="macros"),
    # refined: the generator adds a `Default` that builds a value without the
    # check (the `derive(Default)` bug class); only the constructor audit sees it
    Mutant("refined-default", "lib.rs",
           "    let conversions = if predicate.is_some() {\n        quote! {\n",
           "    let conversions = if predicate.is_some() {\n        quote! {\n"
           "            impl ::core::default::Default for #name {\n"
           "                fn default() -> Self { Self(::core::default::Default::default()) }\n"
           "            }\n",
           (), crate="macros", audit="constructor audit"),
    # newtype/refined: the user's attributes (derives among them) not forwarded
    # to the generated struct
    Mutant("attributes-dropped", "lib.rs",
           "            #(#attrs)*\n            pub struct #name(#inner);\n",
           "            pub struct #name(#inner);\n",
           tuple(I + f"{ty}_derived_spec" for ty in REFINED_TYPES) + (I + "tag_control_spec",),
           crate="macros"),
    # requires: the negation dropped, so exactly the valid calls are refused
    Mutant("requires-inverted", "lib.rs",
           "            if !(#cond) {",
           "            if (#cond) {",
           DEPOSIT + WITHDRAW + SCALE + SHARE + EXAMPLES, crate="macros"),
    # requires: no precondition check at all
    Mutant("requires-dropped", "lib.rs",
           "            #(#checks_pre)*\n            #(#takes)*\n",
           "            #(#takes)*\n",
           DEPOSIT + WITHDRAW + SCALE + SHARE + EXAMPLES, crate="macros"),
    # requires: checked only after the body has run
    Mutant("requires-after-body", "lib.rs",
           "            #(#checks_pre)*\n            #(#takes)*\n" + BODY,
           "            #(#takes)*\n" + BODY + "            #(#checks_pre)*\n",
           DEPOSIT + WITHDRAW + SCALE + SHARE + EXAMPLES, crate="macros"),
    # old(): the snapshot taken after the body, so `old(*balance)` sees its write
    Mutant("snapshot-after-body", "lib.rs",
           "            #(#takes)*\n" + BODY,
           BODY + "            #(#takes)*\n",
           WITHDRAW + EXAMPLES, crate="macros"),
    # ensures: no postcondition check at all
    Mutant("ensures-skipped", "lib.rs",
           "                #(#checks_post)*\n",
           "",
           DEPOSIT + WITHDRAW + SCALE + EXAMPLES, crate="macros"),
    # ensures: a postcondition violation reported as a precondition violation
    Mutant("ensures-reported-as-requires", "lib.rs",
           "                    ::tauten::ContractViolation::ensures(#function, #text),",
           "                    ::tauten::ContractViolation::requires(#function, #text),",
           DEPOSIT + WITHDRAW + SCALE + EXAMPLES, crate="macros"),
)
PUBLISH = (I + "publish_step_model", I + "publish_reachable_model")
Dur = "Tauten.Durable."
DURABLE = (Dur + "publish_step_model", Dur + "publish_old_or_new", Dur + "publish_durable_on_done", Dur + "publish_stops_on_failure",
           Dur + "publish_frame", Dur + "posix_done_reachable", Dur + "old_or_new_needs_rename_atomic",
           Dur + "old_or_new_needs_sync_file", Dur + "durable_needs_sync_dir",
           # the absent-target companions (#58)
           Dur + "publish_absent_or_new", Dur + "publish_absent_durable_on_done",
           Dur + "posix_absent_done_reachable", Dur + "absent_or_new_needs_sync_file",
           Dur + "absent_durable_needs_sync_dir", Dur + "absent_durable_needs_rename_atomic",
           # create_step calls step
           Dur + "create_new_never_replaces", Dur + "publish_create_step_model")
RUNTIME_MUTANTS = (
    # publish: a failure abandons the temporary file instead of removing it
    Mutant("cleanup-skipped", "publish.rs",
           "        (Phase::Writing | Phase::Written | Phase::Synced | Phase::Cleaning, Event::Err) => {\n            (Phase::Cleaning, Command::RemoveTemp)\n        }",
           "        (Phase::Writing | Phase::Written | Phase::Synced | Phase::Cleaning, Event::Err) => {\n            (Phase::Failed, Command::Nothing)\n        }",
           PUBLISH + DURABLE, crate="runtime"),
    # publish: the rename is issued before the temporary file is synced
    Mutant("rename-before-sync", "publish.rs",
           "        (Phase::Writing, Event::Ok) => (Phase::Written, Command::SyncTemp),",
           "        (Phase::Writing, Event::Ok) => (Phase::Written, Command::Rename),",
           PUBLISH + DURABLE, crate="runtime"),
    # publish: the temporary file is never synced (A7)
    Mutant("skip-sync", "publish.rs",
           "        (Phase::Writing, Event::Ok) => (Phase::Written, Command::SyncTemp),",
           "        (Phase::Writing, Event::Ok) => (Phase::Written, Command::Nothing),",
           PUBLISH + DURABLE, crate="runtime"),
    # publish: a failed sync is taken as a success (A7)
    Mutant("failure-ignored", "publish.rs",
           "        (Phase::Written, Event::Ok) => (Phase::Synced, Command::Rename),",
           "        (Phase::Written, Event::Ok | Event::Err) => (Phase::Synced, Command::Rename),",
           PUBLISH + DURABLE, crate="runtime"),
    # publish: content reported durable before the directory sync (A7)
    Mutant("durable-too-early", "publish.rs",
           "        Phase::Done => true,\n        Phase::Idle",
           "        Phase::Done | Phase::Renamed => true,\n        Phase::Idle",
           (Dur + "durable_model", Dur + "publish_durable_on_done", Dur + "durable_needs_sync_dir",
            Dur + "publish_absent_durable_on_done", Dur + "absent_durable_needs_sync_dir",
            Dur + "absent_durable_needs_rename_atomic"), crate="runtime"),
    # publish: the directory is never synced after the rename, so a first
    # publish can lose its new name (#58)
    Mutant("skip-dir-sync", "publish.rs",
           "        (Phase::Synced, Event::Ok) => (Phase::Renamed, Command::SyncDir),",
           "        (Phase::Synced, Event::Ok) => (Phase::Renamed, Command::Nothing),",
           PUBLISH + DURABLE, crate="runtime"),
    # create-new: the final move replaces an existing target (A7)
    Mutant("replace-under-create-new", "publish.rs",
           "        (next, Command::Rename) => (next, Command::RenameNoReplace),",
           "        (next, Command::Rename) => (next, Command::Rename),",
           (Dur + "publish_create_step_model", Dur + "create_new_never_replaces"), crate="runtime"),
    # stamped evidence: a stale stamp is accepted (A5)
    Mutant("stamp-ignored", "origin.rs",
           "            Verdict::Stale => Err(Refused::Stale),",
           "            Verdict::Stale => Ok(Evidence::__mint(self.fact, subject)),",
           (I + "stale_refused",), crate="runtime"),
    # stamped evidence: the verdicts are swapped, a current stamp is refused
    # and a stale one is accepted (A5)
    Mutant("stale-accepted", "origin.rs",
           "            Verdict::Current => Ok(Evidence::__mint(self.fact, subject)),",
           "            Verdict::Current => Err(Refused::Stale),",
           (I + "fresh_accepted", I + "exhausted_unchanged"), crate="runtime"),
    # stamped evidence: a stamp about another subject is accepted (#96)
    Mutant("subject-ignored", "origin.rs",
           "            Verdict::OtherSubject => Err(Refused::OtherSubject),",
           "            Verdict::OtherSubject => Ok(Evidence::__mint(self.fact, subject)),",
           (I + "other_subject_refused",), crate="runtime"),
    # stamped evidence: a stamp from another incarnation is accepted (#96)
    Mutant("incarnation-ignored", "origin.rs",
           "            Verdict::OtherIncarnation => Err(Refused::OtherIncarnation),",
           "            Verdict::OtherIncarnation => Ok(Evidence::__mint(self.fact, subject)),",
           (I + "other_incarnation_refused",), crate="runtime"),
)

MUTANTS = MUTANTS + MACRO_MUTANTS + RUNTIME_MUTANTS

# lake reports `error: <path>.lean:<line>:<col>: <message>`
SORRY_DEPENDENT = re.compile(r"SORRY_DEPENDENT (?P<name>\S+)")
REPORTER = """

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for entry in env.constants.map₂.toList do
    if (`Tauten).isPrefixOf entry.1 && entry.2.isThm then
      let axioms ← liftCoreM (Lean.collectAxioms entry.1)
      if axioms.contains ``sorryAx then
        logInfo m!"SORRY_DEPENDENT {entry.1}"
"""
ERROR = re.compile(r"^error:\s*(?P<file>[^\s:]+\.lean):(?P<line>\d+):(?P<col>\d+):", re.M)
CUT_SHORT = re.compile(r"^error: Lean exited with code (?!1$)\d+$", re.M)


def cut_short(returncode: int, output: str) -> bool:
    """Whether a failed `lake build` ended early instead of failing its
    proofs. Lean and lake exit with 1 when a proof fails; any other status
    (137: killed, for one by the container's memory limit) means the errors
    reported are not the whole set, so the build is not a calibration."""
    return returncode != 1 or CUT_SHORT.search(output) is not None


DECLARATION = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|instance)\s+(?P<name>[^\s:(]+)", re.M)
NAMESPACE = re.compile(r"^namespace\s+(?P<name>\S+)", re.M)


def declarations(path: Path) -> list[tuple[int, str]]:
    """(line, fully qualified name) of every declaration in a theorem file."""
    namespace = ""
    found = []
    for number, line in enumerate(path.read_text().splitlines(), start=1):
        if match := NAMESPACE.match(line):
            namespace = match.group("name") + "."
            continue
        if line.startswith("end "):
            namespace = ""
            continue
        if match := DECLARATION.match(line):
            found.append((number, namespace + match.group("name")))
    return found


def attribute(file: Path, line: int) -> str | None:
    enclosing = None
    for start, name in declarations(file):
        if start <= line:
            enclosing = name
    return enclosing


def failing_theorems(output: str, project: Path) -> tuple[set[str], list[str]]:
    failures: set[str] = set()
    unattributed: list[str] = []
    for match in ERROR.finditer(output):
        file = (project / match.group("file")).resolve()
        try:
            relative = file.relative_to(project)
        except ValueError:
            unattributed.append(match.group(0))
            continue
        if relative.parts[0] != "Tauten" or not file.exists():
            unattributed.append(str(relative))
            continue
        name = attribute(file, int(match.group("line")))
        if name is None:
            unattributed.append(str(relative))
        else:
            failures.add(name)
    return failures, unattributed


def run(command: list[str], cwd: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    # Its own session: a timeout kills the command and everything it
    # started (lake's lean processes, cargo's rustc), not the child alone.
    with subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, env={**os.environ, **(env or {})},
                          start_new_session=True) as process:
        try:
            output, _ = process.communicate(timeout=1800)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            raise
    return subprocess.CompletedProcess(command, process.returncode, output)


def mutate(source: Path, mutant: Mutant) -> None:
    text = source.read_text()
    if text.count(mutant.before) != 1:
        raise SystemExit(f"FAIL {mutant.name}: mutation site does not match exactly once")
    source.write_text(text.replace(mutant.before, mutant.after))


def translate(mutant: Mutant, scratch: Path) -> Path:
    """Translate the crate the mutant affects; return the Lean file written."""
    if mutant.crate == "kernel":
        crate = scratch / "crate"
        shutil.copytree(KERNEL, crate, ignore=shutil.ignore_patterns("target"))
        mutate(crate / "src" / mutant.file, mutant)
        command = ["sh", str(PROOFS / "extract.sh"), str(crate), str(scratch / "fresh"),
                   "--", "-abort-on-error"]
        extraction = run(command, ROOT, {"EXTRACT_AS": str(KERNEL.relative_to(ROOT))})
        produced = scratch / "fresh" / "TautenCheckKernel.lean"
    elif mutant.crate in ("macros", "runtime"):
        # A scratch copy of the crates the instance crate reaches, at their
        # repository paths, with proofs/extract.sh, so the translation of the
        # unchanged instance sources is placed exactly as the gate places it.
        tree = scratch / "tree"
        (tree / "proofs").mkdir(parents=True)
        for name in ("Cargo.toml", "Cargo.lock"):
            shutil.copy2(ROOT / name, tree / name)
        shutil.copy2(PROOFS / "extract.sh", tree / "proofs" / "extract.sh")
        for name in INSTANCE_TREE:
            shutil.copytree(ROOT / "crates" / name, tree / "crates" / name,
                            ignore=shutil.ignore_patterns("target"))
        source = "tauten-macros" if mutant.crate == "macros" else "tauten"
        mutate(tree / "crates" / source / "src" / mutant.file, mutant)
        command = ["sh", str(tree / "proofs" / "extract.sh"),
                   str(tree / "crates" / "tauten-proof-instances"), str(scratch / "fresh"),
                   "--", "-abort-on-error"]
        extraction = run(command, tree)
        produced = scratch / "fresh" / "TautenProofInstances.lean"
    else:
        raise SystemExit(f"FAIL {mutant.name}: unknown crate {mutant.crate}")
    if extraction.returncode != 0 or not produced.exists():
        print(extraction.stdout)
        raise SystemExit(f"FAIL {mutant.name}: the mutated code did not translate")
    return produced


def emit(**fields) -> None:
    """A result line for `cargo tauten proofs` (proofs/report.py, P5)."""
    print("TAUTEN-PROOFS " + json.dumps(fields, sort_keys=True), flush=True)


def calibrate(mutant: Mutant, scratch: Path) -> None:
    produced = translate(mutant, scratch)
    # The committed translation of every crate, with the mutated one replaced.
    shutil.copytree(PROOFS / "Extracted", scratch / "Extracted")
    if not (scratch / "Extracted" / produced.name).exists():
        raise SystemExit(f"FAIL {mutant.name}: {produced.name} is not in proofs/Extracted")
    if (scratch / "Extracted" / produced.name).read_text() == produced.read_text():
        raise SystemExit(f"FAIL {mutant.name}: the mutation does not change the translation")
    shutil.copy2(produced, scratch / "Extracted" / produced.name)

    project = scratch / "proofs"
    project.mkdir()
    for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json", "Tauten.lean", "Audit.lean"):
        shutil.copy2(PROOFS / name, project / name)
    shutil.copytree(PROOFS / "Tauten", project / "Tauten")
    for theorems in (project / "Tauten").glob("*.lean"):
        text = theorems.read_text()
        # Files without theorems (the assumption attribute, which declares
        # an `initialize`) get no reporter.
        if "\ntheorem " in text:
            theorems.write_text(text + REPORTER)
    shutil.copytree(scratch / "Extracted", project / "Extracted")
    (project / ".lake").mkdir()
    os.symlink(PROOFS / ".lake" / "packages", project / ".lake" / "packages")

    build = run(["lake", "build"], project)
    if build.returncode == 0:
        raise SystemExit(f"FAIL {mutant.name}: the proofs still build against the mutated code")
    if cut_short(build.returncode, build.stdout):
        # Neither `killed` nor `survived` can be read off it.
        print(build.stdout)
        raise SystemExit(f"FAIL {mutant.name}: the build was cut short "
                         f"(lake exited with {build.returncode}); raise TAUTEN_PROOFS_MEMORY "
                         "or lower TAUTEN_MUTANT_JOBS")
    failures, unattributed = failing_theorems(build.stdout, project)
    if mutant.audit is not None:
        # Only the audit may fail, with the expected text, and no claim may break.
        if failures or any(entry != "Audit.lean" for entry in unattributed) or not unattributed:
            print(build.stdout)
            raise SystemExit(f"FAIL {mutant.name}: expected only Audit.lean to fail; "
                             f"theorems {sorted(failures)}, elsewhere {unattributed}")
        if mutant.audit not in build.stdout:
            print(build.stdout)
            raise SystemExit(f"FAIL {mutant.name}: Audit.lean failed without '{mutant.audit}'")
        print(f"calibration: {mutant.name} fails the audit ({mutant.audit})", flush=True)
        emit(mutant=mutant.name, status="killed", broken=[])
        return
    if unattributed:
        print(build.stdout)
        raise SystemExit(f"FAIL {mutant.name}: errors outside the theorem files: {unattributed}")
    dependent = set(SORRY_DEPENDENT.findall(build.stdout))
    broken = (failures | dependent) & claims()
    expected = set(mutant.fails)
    if not broken or not expected <= broken:
        print(build.stdout)
        print(f"failing: {sorted(failures)}; dependent: {sorted(dependent)}")
        raise SystemExit(f"FAIL {mutant.name}: expected {sorted(expected)} to break, got {sorted(broken)}")
    if broken - expected:
        print(build.stdout)
        raise SystemExit(f"FAIL {mutant.name}: unexpected broken claims {sorted(broken - expected)}")
    helpers = sorted(failures - claims())
    note = f" (failing lemmas: {', '.join(helpers)})" if helpers else ""
    print(f"calibration: {mutant.name} breaks {', '.join(sorted(broken))}{note}", flush=True)
    emit(mutant=mutant.name, status="killed", broken=sorted(broken))


def claims() -> set[str]:
    """The required claims of the axiom audit."""
    return set(re.findall(r"``(Tauten[\w.]+)", (PROOFS / "Audit.lean").read_text()))


def unclaimed() -> list[str]:
    """Theorems a mutant names that the axiom audit does not require: a
    rename would then pass the audit and be caught only here."""
    return sorted({name for m in MUTANTS for name in m.fails} - claims())


def main() -> None:
    if missing := unclaimed():
        raise SystemExit(f"FAIL: theorems named by mutants are not audited claims: {missing}")
    selected = set(sys.argv[1:])
    mutants = [m for m in MUTANTS if not selected or m.name in selected]
    if selected and len(mutants) != len(selected):
        raise SystemExit(f"unknown mutant(s): {sorted(selected - {m.name for m in mutants})}")
    # Every mutant runs even after a failure, so one gate run reports them all.
    # TAUTEN_MUTANT_JOBS > 1 calibrates that many at once (each in its own
    # scratch directory); results are reported as they finish.
    def one(mutant: Mutant) -> str | None:
        with tempfile.TemporaryDirectory(prefix=f"mutant-{mutant.name}-") as directory:
            # Status: `survived` only when the proofs still build against the
            # mutant; `timeout` when a build ran out of time; `other` when
            # it failed for a reason other than the named theorems.
            try:
                calibrate(mutant, Path(directory))
                return None
            except subprocess.TimeoutExpired:
                print(f"FAIL {mutant.name}: timed out", flush=True)
                emit(mutant=mutant.name, status="timeout", broken=[])
                return mutant.name
            except SystemExit as error:
                print(error, flush=True)
                status = "survived" if "still build" in str(error) else "other"
                emit(mutant=mutant.name, status=status, broken=[])
                return mutant.name

    jobs = max(1, int(os.environ.get("TAUTEN_MUTANT_JOBS", "1") or "1"))
    if jobs == 1:
        results = [one(m) for m in mutants]
    else:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(one, mutants))
    failed: list[str] = [r for r in results if r is not None]
    if failed:
        raise SystemExit(f"FAIL: {len(failed)} mutant(s) not calibrated: {failed}")
    print(f"PROOF_CALIBRATIONS={len(mutants)}", flush=True)


if __name__ == "__main__":
    main()
