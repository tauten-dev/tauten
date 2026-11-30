//! `cargo tauten obligations`: in kernel crates, arithmetic and indexing
//! findings (TAU-N001, TAU-N002, TAU-P003) read as proof obligations.
//!
//! Each one is `proved` (subsumed by a recorded proof that the function
//! never fails, `proofs/claims.json`), `open, baselined` (accepted by the
//! ratchet) or `open` (new: it fails `check`). The counts are the ones
//! `check` already decides; nothing new is judged here.
//!
//! Only TAU-N001 and TAU-P003 can be proved (`proofs::SUBSUMABLE`). A lossy
//! cast (TAU-N002) never fails, it changes the value, so a never-fails proof
//! says nothing about it: it is discharged only by a lossless or checked
//! conversion, and is listed as such.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::ExitCode;

use anyhow::Result;
use tauten_check::baseline;
use tauten_check::proofs::SUBSUMABLE;
use tauten_check::{Diagnostic, Profile, Tier};

use crate::baseline_file;

/// The rules whose kernel findings are obligations.
pub const RULES: [&str; 3] = ["TAU-N001", "TAU-N002", "TAU-P003"];

#[derive(Default)]
struct Counts {
    proved: u64,
    /// Subsumed under a named assumption (`ALLOC.object-size`): counted
    /// apart from `proved`, never called proved.
    assumed: u64,
    baselined: u64,
    open: u64,
}

impl Counts {
    /// Counts saturate: a workspace cannot hold `u64::MAX` findings.
    const fn total(&self) -> u64 {
        self.proved
            .saturating_add(self.assumed)
            .saturating_add(self.baselined)
            .saturating_add(self.open)
    }

    /// The counts as printed: the assumed ones only when there are any, so a
    /// project that uses no assumption sees the same line as before.
    fn line(&self) -> String {
        let assumed = if self.assumed > 0 {
            format!(", {} proved under named assumptions", self.assumed)
        } else {
            String::new()
        };
        format!(
            "{} obligation(s): {} proved{assumed}, {} open and baselined, {} open",
            self.total(),
            self.proved,
            self.baselined,
            self.open
        )
    }

    const fn add(&mut self, other: &Self) {
        self.proved = self.proved.saturating_add(other.proved);
        self.assumed = self.assumed.saturating_add(other.assumed);
        self.baselined = self.baselined.saturating_add(other.baselined);
        self.open = self.open.saturating_add(other.open);
    }
}

/// Print the obligations of every kernel crate. Fails when an obligation
/// is open and not baselined, exactly as `check` does for it.
pub fn run(
    profile: &Profile,
    root: &Path,
    diags: Vec<Diagnostic>,
    list: bool,
    selection: Option<&[String]>,
) -> Result<ExitCode> {
    let obligations: Vec<Diagnostic> = diags
        .into_iter()
        .filter(|d| d.tier == Some(Tier::Kernel) && RULES.contains(&d.id.as_str()))
        .collect();
    let mut counts: BTreeMap<String, Counts> = BTreeMap::new();
    let (proved, unproved): (Vec<Diagnostic>, Vec<Diagnostic>) = obligations
        .into_iter()
        .partition(|d| d.subsumed_by.is_some());
    for d in &proved {
        let c = counts.entry(d.krate.clone()).or_default();
        if d.subsumed_under.is_empty() {
            c.proved = c.proved.saturating_add(1);
        } else {
            c.assumed = c.assumed.saturating_add(1);
        }
    }
    let path = root.join(baseline_file::DEFAULT_NAME);
    let open: Vec<Diagnostic> = if path.is_file() {
        let accepted = baseline_file::read(&path)?;
        // Under `--package` only the named crates' entries are matched.
        let accepted = match selection {
            Some(names) => accepted.restricted_to(names),
            None => accepted,
        };
        let applied = baseline::apply(profile, &accepted, unproved.clone());
        // Entries for other findings are not this command's business.
        let open: Vec<Diagnostic> = applied
            .diagnostics
            .into_iter()
            .filter(|d| RULES.contains(&d.id.as_str()))
            .collect();
        let mut remaining = open.clone();
        for d in &unproved {
            if let Some(i) = remaining.iter().position(|r| r == d) {
                remaining.swap_remove(i);
            } else {
                let c = counts.entry(d.krate.clone()).or_default();
                c.baselined = c.baselined.saturating_add(1);
                if list {
                    print_one(d, "open, baselined");
                }
            }
        }
        open
    } else {
        unproved
    };
    for d in &open {
        let c = counts.entry(d.krate.clone()).or_default();
        c.open = c.open.saturating_add(1);
    }
    if list {
        for d in &proved {
            let by = d.subsumed_by.as_deref().unwrap_or("");
            if d.subsumed_under.is_empty() {
                print_one(d, &format!("proved by {by}"));
            } else {
                print_one(
                    d,
                    &format!("proved by {by} under {}", d.subsumed_under.join(", ")),
                );
            }
        }
        for d in &open {
            print_one(d, "open");
        }
    }
    let mut total = Counts::default();
    for (krate, c) in &counts {
        println!("{krate}: {}", c.line());
        total.add(c);
    }
    println!(
        "tauten: {}",
        total
            .line()
            .replacen("obligation(s)", "obligation(s) in kernel crates", 1)
    );
    Ok(if total.open == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn print_one(d: &Diagnostic, state: &str) {
    let only = if SUBSUMABLE.contains(&d.id.as_str()) {
        ""
    } else {
        " (a proof cannot discharge this; use a lossless or checked conversion)"
    };
    println!(
        "{}:{}:{}: {} ({}): {state}{only}",
        d.file.as_deref().unwrap_or(&d.krate),
        d.line.unwrap_or(0),
        d.column.unwrap_or(0),
        d.id,
        d.message
    );
}
