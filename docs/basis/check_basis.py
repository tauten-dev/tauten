#!/usr/bin/env python3
"""Executable completeness-basis checker for Tauten (TB01..TB20).

NOT EVIDENCE. Compares hand-written tables with each other and with counts
written into this file; it runs no tool, says nothing about what tauten does,
and no gate runs it. Kept for reference until the model is rebuilt under
docs/method/world-model-objectives.md.

Validates:
  1. Schema and epistemic honesty of docs/basis/tools.toml and docs/basis/tasks.toml.
  2. Exact TB01..TB20 coverage, carrier composition along every tool chain,
     and honest v2.11.1 vs v2.12/v3.0 accounting (7 PASS / 4 PARTIAL / 9 FAIL -> 20/20 PASS).
  3. Degenerate-verifier negative controls: dropping weakened tools MUST cause
     the exact named TB obligations to fail.
  4. Presence, zero-inline-mutant hygiene, and byte-identical single-line perturbation
     mutant calibration (`models/relational/mutants/M01..M13_*.als`) of
     `models/relational/TautenVerifier.als` (`TAU-A105`).

Stdlib only (Python 3.11+ tomllib); zero external dependencies.
"""

from __future__ import annotations

import pathlib
import re
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[2]
TOOLS_PATH = ROOT / "docs" / "basis" / "tools.toml"
TASKS_PATH = ROOT / "docs" / "basis" / "tasks.toml"
MODEL_PATH = ROOT / "models" / "relational" / "TautenVerifier.als"
MUTANTS_DIR = ROOT / "models" / "relational" / "mutants"

VALID_GRADES = {
    "proved",
    "proved-under-assumptions",
    "bounded-model",
    "compiler-mir",
    "tested",
    "capability-runtime",
    "heuristic",
}
VALID_STATUSES = {
    "shipped-v2.11.1",
    "v2.12-m1",
    "v2.12-m2",
    "v3.0-m3",
    "v3.0-m4",
}
VALID_AXIOMS = {f"TA{i}" for i in range(1, 9)}
VALID_ADVERSARIES = {f"TAdv{i}" for i in range(1, 9)}
VALID_TASK_STATUSES = {"PASS", "PARTIAL", "FAIL"}

EXPECTED_ALLOY_ASSERTIONS = [
    "SoundTransitiveEffectAndStartupConfinement",
    "SoundInwardRingDagAndHostIsolation",
    "ZeroDeadKernelAndNoUncheckedCriticalBypass",
    "SoundAlloyRustBijectionAndNonVacuousTraceRefinement",
    "SoundStampRejectsCrossCellConfusedDeputy",
]

EXPECTED_ALLOY_HAPPY_RUNS = [
    "HappyPath_FullSixRingWorkspaceWithAlloySync",
]

EXPECTED_PERTURBATION_MUTANTS = {
    "M01_direct_calls_only_no_closures_dyn": "SoundTransitiveEffectAndStartupConfinement",
    "M02_allow_unmodeled_ext_in_pure": "SoundTransitiveEffectAndStartupConfinement",
    "M03_allow_startup_outside_ring5": "SoundTransitiveEffectAndStartupConfinement",
    "M04_allow_test_mock_caps_in_prod": "SoundTransitiveEffectAndStartupConfinement",
    "M05_allow_cli_to_depend_on_host": "SoundInwardRingDagAndHostIsolation",
    "M06_direct_only_global_deny_misses_transitive_ext": "SoundInwardRingDagAndHostIsolation",
    "M07_draw_free_unconfined_critical_sink": "ZeroDeadKernelAndNoUncheckedCriticalBypass",
    "M08_dead_uncalled_ring0_proof": "ZeroDeadKernelAndNoUncheckedCriticalBypass",
    "M09_unmapped_rust_variant_drift": "SoundAlloyRustBijectionAndNonVacuousTraceRefinement",
    "M10_allow_inline_mutant_and_skip_nontautology_probe": "SoundAlloyRustBijectionAndNonVacuousTraceRefinement",
    "M11_confounded_multi_guard_perturbation_mutant": "SoundAlloyRustBijectionAndNonVacuousTraceRefinement",
    "M12_shadow_model_without_rust_trace_rejection": "SoundAlloyRustBijectionAndNonVacuousTraceRefinement",
    "M13_v211_rev_only_stamp_cross_cell_commit": "SoundStampRejectsCrossCellConfusedDeputy",
}


def extract_assert_blocks(als_text: str) -> dict[str, str]:
    blocks: dict[str, str] = {}
    for m in re.finditer(r"\bassert\s+(\w+)\s*\{", als_text):
        name = m.group(1)
        idx = m.end()
        depth = 1
        while idx < len(als_text) and depth > 0:
            if als_text[idx] == "{":
                depth += 1
            elif als_text[idx] == "}":
                depth -= 1
            idx += 1
        blocks[name] = als_text[m.start() : idx]
    return blocks


def load_toml(path: pathlib.Path) -> dict:
    with path.open("rb") as fh:
        return tomllib.load(fh)


def evaluate_chain(task: dict, available_tools: dict[str, dict]) -> tuple[bool, str]:
    chain = task.get("chain", [])
    if not chain:
        return False, "empty chain"
    cur_carrier = task["start_carrier"]
    for tid in chain:
        tool = available_tools.get(tid)
        if tool is None:
            return False, f"missing tool '{tid}'"
        if tool["epistemic_grade"] == "heuristic":
            return False, f"heuristic tool '{tid}' forbidden in soundness basis (TA8)"
        if tool["input_carrier"] != cur_carrier:
            return (
                False,
                f"carrier mismatch at '{tid}': expected '{cur_carrier}', got '{tool['input_carrier']}'",
            )
        cur_carrier = tool["output_carrier"]
    if cur_carrier != task["goal_carrier"]:
        return (
            False,
            f"goal carrier mismatch: ended at '{cur_carrier}', expected '{task['goal_carrier']}'",
        )
    return True, "ok"


def main() -> int:
    errors: list[str] = []

    tools_doc = load_toml(TOOLS_PATH)
    tasks_doc = load_toml(TASKS_PATH)

    tools: dict[str, dict] = {}
    for entry in tools_doc.get("tool", []):
        tid = entry["id"]
        if tid in tools:
            errors.append(f"duplicate tool id: {tid}")
        if entry["epistemic_grade"] not in VALID_GRADES:
            errors.append(f"tool {tid}: invalid epistemic_grade {entry['epistemic_grade']}")
        if entry["status"] not in VALID_STATUSES:
            errors.append(f"tool {tid}: invalid status {entry['status']}")
        if entry["status"] == "shipped-v2.11.1":
            if not entry.get("evidence"):
                errors.append(f"shipped tool {tid}: missing evidence")
        else:
            if not re.fullmatch(r"#\d+", str(entry.get("issue", ""))):
                errors.append(f"planned tool {tid}: missing valid issue reference (#NNN)")
        for ax in entry.get("axioms", []):
            if ax not in VALID_AXIOMS:
                errors.append(f"tool {tid}: unknown axiom {ax}")
        tools[tid] = entry

    tasks = tasks_doc.get("task", [])
    expected_ids = [f"TB{i:02d}" for i in range(1, 21)]
    seen_ids = [t["id"] for t in tasks]
    if seen_ids != expected_ids:
        errors.append(f"task ids must be exact TB01..TB20 in order; got {seen_ids}")

    shipped_tools = {k: v for k, v in tools.items() if v["status"] == "shipped-v2.11.1"}

    v211_counts = {"PASS": 0, "PARTIAL": 0, "FAIL": 0}
    target_pass = 0

    for task in tasks:
        tid = task["id"]
        if not task.get("source_repos"):
            errors.append(f"{tid}: missing source_repos")
        if task["adversary"] not in VALID_ADVERSARIES:
            errors.append(f"{tid}: unknown adversary {task['adversary']}")
        for ax in task.get("axioms", []):
            if ax not in VALID_AXIOMS:
                errors.append(f"{tid}: unknown axiom {ax}")
        st = task["v2_11_1_status"]
        if st not in VALID_TASK_STATUSES:
            errors.append(f"{tid}: invalid v2_11_1_status {st}")
        else:
            v211_counts[st] += 1

        # Full target v2.12/v3.0 evaluation
        ok_target, reason_target = evaluate_chain(task, tools)
        if ok_target:
            target_pass += 1
        else:
            errors.append(f"{tid}: target v2.12/v3.0 chain failed: {reason_target}")

        # Honest consistency check against shipped v2.11.1 tools
        ok_shipped, _ = evaluate_chain(task, shipped_tools)
        if st == "PASS" and not ok_shipped:
            errors.append(f"{tid}: marked v2_11_1_status=PASS but chain requires unshipped tool(s)")
        if st in {"PARTIAL", "FAIL"} and ok_shipped:
            errors.append(f"{tid}: marked v2_11_1_status={st} yet chain passes with shipped tools only")

    if (v211_counts["PASS"], v211_counts["PARTIAL"], v211_counts["FAIL"]) != (7, 4, 9):
        errors.append(
            f"expected honest v2.11.1 baseline (7 PASS, 4 PARTIAL, 9 FAIL), got {v211_counts}"
        )
    if target_pass != 20:
        errors.append(f"expected target v2.12/v3.0 coverage 20/20, got {target_pass}/20")

    # Degenerate-verifier negative controls
    controls = tools_doc.get("degenerate_control", [])
    if len(controls) < 6:
        errors.append(f"expected >=6 degenerate_control entries, found {len(controls)}")

    control_results: list[tuple[str, list[str]]] = []
    for ctrl in controls:
        cid = ctrl["id"]
        dropped = set(ctrl["drop_tools"])
        unknown_drops = dropped - set(tools.keys())
        if unknown_drops:
            errors.append(f"control {cid}: drops unknown tools {sorted(unknown_drops)}")
            continue
        weak_tools = {k: v for k, v in tools.items() if k not in dropped}
        actual_failed = [
            t["id"] for t in tasks if not evaluate_chain(t, weak_tools)[0]
        ]
        expected_failed = list(ctrl["must_fail_tasks"])
        if actual_failed != expected_failed:
            errors.append(
                f"control {cid}: expected failures {expected_failed}, got {actual_failed}"
            )
        else:
            control_results.append((cid, actual_failed))

    # Alloy meta-model presence, zero-inline-mutant rule, & byte-identical perturbation mutants (TAU-A105)
    calibrated_by: dict[str, list[str]] = {a: [] for a in EXPECTED_ALLOY_ASSERTIONS}
    if not MODEL_PATH.is_file():
        errors.append(f"missing Alloy meta-model: {MODEL_PATH}")
    else:
        als_text = MODEL_PATH.read_text(encoding="utf-8")
        if re.search(r"\b(?:assert|check)\s+Mutant_\w+", als_text):
            errors.append(
                "TautenVerifier.als contains forbidden inline Mutant_* predicate/check (violates TAU-A105b)"
            )
        if re.search(r"\bTautenFullGateAccepts\s+implies\b", als_text):
            errors.append(
                "TautenVerifier.als wraps assert in Gate implies ... instead of named fact (violates TAU-A105a)"
            )
        base_asserts = extract_assert_blocks(als_text)
        for a in EXPECTED_ALLOY_ASSERTIONS:
            if a not in base_asserts:
                errors.append(f"TautenVerifier.als missing expected assert block: {a}")
            if not re.search(rf"^\s*check\s+{re.escape(a)}\b[^\n]*\bexpect\s+0\b", als_text, re.M):
                errors.append(f"TautenVerifier.als missing `check {a} ... expect 0`")
        for h in EXPECTED_ALLOY_HAPPY_RUNS:
            if not re.search(rf"^\s*run\s+{re.escape(h)}\b[^;{{}}]*?\bexpect\s+1\b", als_text, re.M):
                errors.append(f"TautenVerifier.als missing `run {h} ... expect 1`")

        for mname, target_a in EXPECTED_PERTURBATION_MUTANTS.items():
            mpath = MUTANTS_DIR / f"{mname}.als"
            if not mpath.is_file():
                errors.append(f"missing perturbation mutant: {mpath}")
                continue
            mtext = mpath.read_text(encoding="utf-8")
            if f"//* calibrates: {target_a}" not in mtext:
                errors.append(f"{mname}.als missing `//* calibrates: {target_a}` header")
            m_asserts = extract_assert_blocks(mtext)
            if target_a not in m_asserts or m_asserts.get(target_a) != base_asserts.get(target_a):
                errors.append(
                    f"{mname}.als `assert {target_a}` differs from base TautenVerifier.als (violates TAU-A105b)"
                )
            if not re.search(
                rf"^\s*check\s+{re.escape(target_a)}\b[^\n]*\bexpect\s+1\b", mtext, re.M
            ):
                errors.append(f"{mname}.als missing `check {target_a} ... expect 1`")
            calibrated_by[target_a].append(mname)

        for a, muts in calibrated_by.items():
            if not muts:
                errors.append(f"assert {a} has zero calibrating perturbation mutants (TAU-A105b)")

    if errors:
        print("BASIS CHECK FAILED:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print(
        f"Tauten Completeness Basis (TB01..TB20): OK\n"
        f"  Shipped v2.11.1 baseline : {v211_counts['PASS']} PASS, "
        f"{v211_counts['PARTIAL']} PARTIAL, {v211_counts['FAIL']} FAIL (20 obligations)\n"
        f"  Proposed v2.12 / v3.0    : {target_pass}/20 PASS\n"
        f"  Tools cataloged          : {len(tools)} ({len(shipped_tools)} shipped, {len(tools) - len(shipped_tools)} planned)\n"
        f"  Degenerate controls      : {len(control_results)}/{len(controls)} killed as expected\n"
        f"  TautenVerifier.als base  : {len(EXPECTED_ALLOY_ASSERTIONS)} UNSAT assertions + "
        f"{len(EXPECTED_ALLOY_HAPPY_RUNS)} SAT HappyPath (0 inline Mutant_*)\n"
        f"  TAU-A105 mutants/*.als   : {len(EXPECTED_PERTURBATION_MUTANTS)}/{len(EXPECTED_PERTURBATION_MUTANTS)} "
        f"byte-identical assert perturbations verified"
    )
    for cid, failed in control_results:
        print(f"    [KILLED] {cid} -> fails {', '.join(failed)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
