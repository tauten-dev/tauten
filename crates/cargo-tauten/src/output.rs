//! Human and JSON rendering.

use std::io::{self, Write};

use anyhow::Result;
use tauten_check::{Diagnostic, Profile, Severity, Tier};

pub struct Options<'a> {
    pub json: bool,
    pub all_warnings: bool,
    pub baselined: u64,
    /// Under `--package`: what the run did not do.
    pub not_run: Option<NotRun<'a>>,
}

/// What a package selection left out of a run.
#[derive(Clone, Copy)]
pub struct NotRun<'a> {
    /// The rules that did not run (workspace scope).
    pub rules: &'a [String],
    /// Workspace crates that were not visited.
    pub crates: usize,
}

const NOT_RUN_REASON: &str = "package selection";

pub fn print(diags: &[Diagnostic], options: &Options<'_>) -> Result<()> {
    let Options {
        json,
        all_warnings,
        baselined,
        not_run,
    } = *options;
    let stdout = io::stdout();
    let mut out = stdout.lock();
    if json {
        for d in diags {
            serde_json::to_writer(&mut out, d)?;
            writeln!(out)?;
        }
        if let Some(not_run) = not_run {
            #[derive(serde::Serialize)]
            struct Line<'a> {
                not_run: &'a [String],
                reason: &'static str,
                crates_not_run: usize,
            }
            serde_json::to_writer(
                &mut out,
                &Line {
                    not_run: not_run.rules,
                    reason: NOT_RUN_REASON,
                    crates_not_run: not_run.crates,
                },
            )?;
            writeln!(out)?;
        }
        return Ok(());
    }
    let shown = diags
        .iter()
        .filter(|d| all_warnings || d.severity == Severity::Error);
    for d in shown {
        let label = match (d.severity, &d.subsumed_by) {
            (_, Some(_)) if !d.subsumed_under.is_empty() => "subsumed-under",
            (_, Some(_)) => "subsumed",
            (Severity::Error, None) => "error",
            (Severity::Warning, None) => "warning",
        };
        let tier = d
            .tier
            .map_or_else(|| "untiered".to_owned(), |t| t.to_string());
        let owed = d
            .owed_to
            .as_ref()
            .map_or_else(String::new, |rule| format!(" (owed to {rule})"));
        writeln!(out, "{label}[{}]{owed}: {}", d.id, d.message)?;
        let location = match (&d.file, d.line, d.column) {
            (Some(f), Some(l), Some(c)) => format!("{f}:{l}:{c}"),
            (Some(f), _, _) => f.clone(),
            _ => String::from("<workspace>"),
        };
        // A workspace-scope finding (a record, the profile, the persisted
        // lock) belongs to no crate.
        if d.krate.is_empty() && d.tier.is_none() {
            writeln!(out, "  --> {location} (workspace)")?;
        } else {
            writeln!(out, "  --> {location} ({} crate `{}`)", tier, d.krate)?;
        }
        if let Some(rule) = &d.rule {
            writeln!(out, "  = rule: {rule} (decided by {:?})", d.enforced_by)?;
        }
        if let Some(why) = d.why.as_ref().filter(|_| d.ban.is_some()) {
            writeln!(out, "  = why: {why}")?;
        }
        if let Some(first) = d.stale.as_ref().and_then(|s| s.moved.first()) {
            writeln!(
                out,
                "  = first moved input: {} (claim `{}`)",
                first.input, first.claim
            )?;
        }
        if let Some(theorem) = &d.subsumed_by {
            if d.subsumed_under.is_empty() {
                writeln!(
                    out,
                    "  = subsumed by proof {theorem} ({}; not an error)",
                    crate::proofs::CLAIMS_JSON
                )?;
            } else {
                writeln!(
                    out,
                    "  = subsumed by proof {theorem} under {} ({}; not an error, and not proved: the proof rests on that assumption)",
                    d.subsumed_under.join(", "),
                    crate::proofs::CLAIMS_JSON
                )?;
            }
        } else if let Some(fix) = &d.fix {
            writeln!(out, "  = fix: {fix}")?;
        }
        writeln!(out)?;
    }
    let errors = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let subsumed_all = diags.iter().filter(|d| d.subsumed_by.is_some()).count();
    let assumed = diags
        .iter()
        .filter(|d| d.subsumed_by.is_some() && !d.subsumed_under.is_empty())
        .count();
    let subsumed = subsumed_all.saturating_sub(assumed);
    let warnings = diags
        .len()
        .saturating_sub(errors)
        .saturating_sub(subsumed_all);
    if !all_warnings && warnings > 0 {
        let mut by_rule: std::collections::BTreeMap<(&str, &str), usize> =
            std::collections::BTreeMap::new();
        for d in diags
            .iter()
            .filter(|d| d.severity == Severity::Warning && d.subsumed_by.is_none())
        {
            let slot = by_rule
                .entry((d.id.as_str(), d.rule.as_deref().unwrap_or("")))
                .or_insert(0);
            *slot = slot.saturating_add(1);
        }
        writeln!(out, "warnings (run with --warnings to list them):")?;
        for ((id, title), count) in by_rule {
            writeln!(out, "  {count:>6}  {id}  {title}")?;
        }
    }
    if !all_warnings && subsumed > 0 {
        writeln!(
            out,
            "{subsumed} finding(s) subsumed by proofs ({}; run with --warnings to list them)",
            crate::proofs::CLAIMS_JSON
        )?;
    }
    if !all_warnings && assumed > 0 {
        writeln!(
            out,
            "{assumed} finding(s) subsumed under named assumptions ({}; run with --warnings to list them)",
            crate::proofs::CLAIMS_JSON
        )?;
    }
    let owed = diags.iter().filter(|d| d.owed_to.is_some()).count();
    let mut summary = format!("tauten: {errors} error(s)");
    if owed > 0 {
        summary.push_str(&format!(" ({owed} owed to a stale proof record)"));
    }
    summary.push_str(&format!(", {warnings} warning(s)"));
    if subsumed > 0 {
        summary.push_str(&format!(", {subsumed} subsumed by proofs"));
    }
    if assumed > 0 {
        summary.push_str(&format!(", {assumed} subsumed under named assumptions"));
    }
    if baselined > 0 {
        summary.push_str(&format!(", {baselined} accepted by the baseline"));
    }
    writeln!(out, "{summary}")?;
    if let Some(not_run) = not_run {
        writeln!(
            out,
            "not run ({NOT_RUN_REASON}): {}; {} other crate(s)",
            not_run.rules.join(", "),
            not_run.crates
        )?;
    }
    Ok(())
}

pub fn explain(profile: &Profile, id: Option<&str>) -> Result<()> {
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let Some(id) = id else {
        for rule in profile.rules() {
            writeln!(out, "{}  {}", rule.id, rule.title)?;
        }
        return Ok(());
    };
    let Some(rule) = profile.rule(id) else {
        anyhow::bail!("unknown rule `{id}`; run `cargo tauten explain` to list rules");
    };
    writeln!(out, "{}: {}\n", rule.id, rule.title)?;
    writeln!(out, "Why: {}\n", rule.why)?;
    writeln!(out, "Fix: {}\n", rule.fix)?;
    writeln!(out, "Decided by: {:?}", rule.enforced_by)?;
    if let Some(invariant) = &rule.invariant {
        writeln!(out, "Decides: {invariant}")?;
    }
    writeln!(
        out,
        "Sees: {}; complete: {}",
        rule.sees.as_deref().unwrap_or("unstated"),
        if rule.complete {
            "yes"
        } else {
            "no (a heuristic: it never blocks)"
        }
    )?;
    if let Some(dominion) = &rule.dominion {
        writeln!(out, "Does not see: {dominion}")?;
    }
    writeln!(
        out,
        "Applies to tests: {}",
        if rule.in_tests { "yes" } else { "no" }
    )?;
    writeln!(
        out,
        "Exceptions allowed: {}",
        if rule.exceptions {
            "with #[expect(.., reason)]"
        } else {
            "never"
        }
    )?;
    for tier in Tier::ALL {
        let level = level_name(rule.level(tier));
        writeln!(out, "  {tier:<6} {level}")?;
    }
    if !rule.lints.is_empty() {
        writeln!(out, "Lints: {}", rule.lints.join(", "))?;
    }
    for api in profile.api_bans().iter().filter(|a| a.rule == rule.id) {
        writeln!(out, "Banned ({}): {}", api.note, api.paths.join(", "))?;
    }
    if rule.id == "TAU-A000" {
        for ban in profile.declared() {
            writeln!(
                out,
                "Banned by this workspace ({}): {}: {}",
                ban.tiers.join(", "),
                ban.path,
                ban.reason
            )?;
        }
    }
    Ok(())
}

pub fn profile(profile: &Profile, tier: Tier) -> Result<()> {
    let stdout = io::stdout();
    let mut out = stdout.lock();
    writeln!(
        out,
        "# lint flags for {tier}\n{}\n",
        profile.lint_flags(tier).join(" ")
    )?;
    writeln!(
        out,
        "# clippy.toml for {tier}\n{}",
        profile.clippy_toml(tier, false)?
    )?;
    Ok(())
}

fn level_name(level: Option<tauten_check::Level>) -> &'static str {
    match level {
        None => "-",
        Some(tauten_check::Level::Warn) => "warn",
        Some(tauten_check::Level::Deny) => "deny",
    }
}

/// The rule reference as Markdown; `docs/RULES.md` must equal this output.
pub fn rules_markdown(profile: &Profile) -> String {
    let mut md = String::from(
        "# Rule reference\n\n<!-- Generated by `cargo tauten explain --markdown`; do not edit. -->\n\n\
         | ID | Rule | kernel | core | edge | Tests | Exceptions | Decided by | Complete |\n\
         |---|---|---|---|---|---|---|---|---|\n",
    );
    for rule in profile.rules() {
        md.push_str(&format!(
            "| [{id}](#{anchor}) | {title} | {k} | {c} | {e} | {tests} | {exc} | {by:?} | {complete} |\n",
            id = rule.id,
            anchor = rule.id.to_ascii_lowercase(),
            title = rule.title,
            k = level_name(rule.level(Tier::Kernel)),
            c = level_name(rule.level(Tier::Core)),
            e = level_name(rule.level(Tier::Edge)),
            tests = if rule.in_tests { "yes" } else { "no" },
            exc = if rule.exceptions && rule.enforced_by != tauten_check::EnforcedBy::Tauten {
                "`#[expect]` + reason"
            } else {
                "never"
            },
            by = rule.enforced_by,
            complete = if rule.complete {
                "yes"
            } else {
                "no (heuristic; never blocks)"
            },
        ));
    }
    md.push_str(
        "\nIn `kernel` crates no profile rule admits exceptions (TAU-X004). \
         \"Tests: no\" means the rule is not applied to test targets. \
         A rule is *complete* when it misses no violation among the inputs it \
         sees; each rule below states exactly what it decides, what it reads \
         and what it does not see. An incomplete rule is a heuristic and never \
         blocks, and an input a rule could not read is never reported clean \
         (both proved: `tauten_check_kernel::rule`). Only complete rules are \
         called enforced.\n",
    );
    for rule in profile.rules() {
        md.push_str(&format!(
            "\n## {}\n\n**{}**\n\n{}\n\n**Fix:** {}\n",
            rule.id, rule.title, rule.why, rule.fix
        ));
        if let Some(invariant) = &rule.invariant {
            md.push_str(&format!("\n**Decides:** {invariant}\n"));
        }
        let family = match rule.family {
            Some(tauten_check::profile::Family::Safety) => "safety",
            Some(tauten_check::profile::Family::Obligation) => "obligation",
            Some(tauten_check::profile::Family::Style) => "style",
            None => "unstated",
        };
        md.push_str(&format!(
            "\nFamily: {family}. Sees: {}. Complete: {}.\n",
            rule.sees.as_deref().unwrap_or("unstated"),
            if rule.complete {
                "yes"
            } else {
                "no (heuristic; never blocks)"
            }
        ));
        if let Some(dominion) = &rule.dominion {
            md.push_str(&format!("\n**Does not see:** {dominion}\n"));
        }
        if !rule.fixtures.is_empty() {
            let f: Vec<String> = rule.fixtures.iter().map(|x| format!("`{x}`")).collect();
            md.push_str(&format!("\nReject fixtures: {}\n", f.join(", ")));
        }
        if !rule.lints.is_empty() {
            let lints: Vec<String> = rule.lints.iter().map(|l| format!("`{l}`")).collect();
            md.push_str(&format!("\nLints: {}\n", lints.join(", ")));
        }
        for api in profile.api_bans().iter().filter(|a| a.rule == rule.id) {
            let tiers: Vec<&str> = api.tiers.iter().map(|t| t.name()).collect();
            let paths: Vec<String> = api.paths.iter().map(|p| format!("`{p}`")).collect();
            md.push_str(&format!(
                "\nBanned in {} ({}): {}\n",
                tiers.join(", "),
                api.note,
                paths.join(", ")
            ));
        }
    }
    md
}
