//! Whether the output of a proof gate shows that a calibration ran (`#334`).
//!
//! `cargo tauten proofs` runs a script of the project. That it exits with 0 says nothing
//! about what it did, so the verdict also needs the lines that
//! `TautenMachine.Calibrate` prints. Everything that is missing, empty or not
//! understood is a problem. Nothing here is proved.

use std::collections::{BTreeMap, BTreeSet};

const SUMMARY: &str = "CALIBRATE_SUMMARY";
const SHARD: &str = "CALIBRATE_SHARD";

/// What the calibration lines of one run said.
#[derive(Debug, Default)]
pub struct Calibration {
    /// `CALIBRATE_SUMMARY` lines, each from its keyword on.
    summaries: Vec<String>,
    /// `CALIBRATE_SHARD` lines, the same.
    shards: Vec<String>,
}

struct Summary {
    claims: u64,
    perturbations: u64,
    failures: u64,
}

struct Shard {
    index: u64,
    count: u64,
    total: u64,
    selected: u64,
}

/// The number in `name=number`.
fn number(word: Option<&str>, name: &str) -> Option<u64> {
    let digits = word?.strip_prefix(name)?.strip_prefix('=')?;
    let all_digits = digits.bytes().all(|b| b.is_ascii_digit());
    all_digits.then(|| digits.parse().ok()).flatten()
}

fn parse_summary(line: &str) -> Option<Summary> {
    let mut words = line.split_whitespace().skip(1);
    let summary = Summary {
        claims: number(words.next(), "claims")?,
        perturbations: number(words.next(), "perturbations")?,
        failures: number(words.next(), "failures")?,
    };
    words.next().is_none().then_some(summary)
}

fn parse_shard(line: &str) -> Option<Shard> {
    let mut words = line.split_whitespace().skip(1);
    let (index, count) = words.next()?.split_once('/')?;
    let shard = Shard {
        index: index.parse().ok()?,
        count: count.parse().ok()?,
        total: number(words.next(), "total")?,
        selected: number(words.next(), "selected")?,
    };
    (shard.index < shard.count && words.next().is_none()).then_some(shard)
}

impl Calibration {
    /// Take in one line of output. Lake puts a position in front of some lines.
    pub fn read(&mut self, line: &str) {
        for (keyword, lines) in [(SUMMARY, &mut self.summaries), (SHARD, &mut self.shards)] {
            if let Some(at) = line.find(keyword) {
                lines.push(line[at..].trim().to_owned());
            }
        }
    }

    /// Add what another stream of the same run said.
    pub fn merge(&mut self, other: Self) {
        self.summaries.extend(other.summaries);
        self.shards.extend(other.shards);
    }

    /// The last summary line, for reports.
    pub fn last_summary(&self) -> Option<&str> {
        self.summaries.last().map(String::as_str)
    }

    /// Why this output does not show that every claim was calibrated. Empty if it does.
    pub fn problems(&self) -> Vec<String> {
        if self.summaries.is_empty() {
            return vec![format!(
                "no calibration: the script printed no `{SUMMARY}` line, so the Lean build did \
                 not run, or it does not run the calibration"
            )];
        }
        let mut problems = Vec::new();

        // The shards `k/n` of one list of claims, by `n` and the length of the list.
        let mut ran: BTreeMap<(u64, u64), BTreeSet<u64>> = BTreeMap::new();
        let mut empty_shards = 0;
        for line in &self.shards {
            let Some(shard) = parse_shard(line) else {
                problems.push(format!(
                    "a shard line that tauten does not understand: `{line}`"
                ));
                continue;
            };
            ran.entry((shard.count, shard.total))
                .or_default()
                .insert(shard.index);
            if shard.selected == 0 && shard.total > 0 {
                empty_shards += 1;
            }
        }
        for ((count, total), indices) in &ran {
            let ran = indices.len() as u64;
            if ran < *count {
                problems.push(format!(
                    "{ran} of {count} shards ran, so some of the {total} claim(s) were not \
                     calibrated (`TAUTEN_CALIBRATE_SHARD` selects a shard)"
                ));
            }
        }
        if self.summaries.len() < self.shards.len() {
            problems.push(format!(
                "{} shard(s) started and {} finished",
                self.shards.len(),
                self.summaries.len()
            ));
        }

        for line in &self.summaries {
            let Some(summary) = parse_summary(line) else {
                problems.push(format!(
                    "a summary that tauten does not understand: `{line}`"
                ));
                continue;
            };
            if summary.failures > 0 {
                problems.push(format!(
                    "{} calibration failure(s): `{line}`",
                    summary.failures
                ));
            } else if summary.claims == 0 && empty_shards > 0 {
                // More shards than claims: this one had nothing to do.
                empty_shards -= 1;
            } else if summary.claims == 0 {
                problems.push(format!(
                    "zero claims: the proof inventory is empty, so nothing was checked: `{line}`"
                ));
            } else if summary.perturbations < summary.claims {
                problems.push(format!(
                    "fewer perturbations than claims, so a claim was not tested: `{line}`"
                ));
            }
        }
        problems
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn problems(output: &str) -> Vec<String> {
        let mut seen = Calibration::default();
        output.lines().for_each(|l| seen.read(l));
        seen.problems()
    }

    #[track_caller]
    fn accepts(output: &str) {
        assert_eq!(problems(output), Vec::<String>::new(), "{output}");
    }

    #[track_caller]
    fn refuses(output: &str, parts: &[&str]) {
        let found = problems(output);
        assert_eq!(found.len(), parts.len(), "{output}\n{found:#?}");
        for (problem, part) in found.iter().zip(parts) {
            assert!(problem.contains(part), "no `{part}` in `{problem}`");
        }
    }

    const GOOD: &str = "CALIBRATE_SUMMARY claims=20 perturbations=21 failures=0";

    #[test]
    fn a_calibration_with_claims_is_accepted() {
        accepts(GOOD);
        accepts(&format!("info: Audit.lean:9:0: {GOOD}\n"));
        // Two audits in one gate.
        accepts(&format!("{GOOD}\nother output\n{GOOD}"));
    }

    #[test]
    fn output_without_a_summary_is_refused() {
        refuses("", &["no calibration"]);
        refuses("proofs/gate.sh: PASSED", &["no calibration"]);
        refuses("CALIBRATE_OK f: tested=1", &["no calibration"]);
    }

    #[test]
    fn zero_claims_are_refused() {
        let zero = "CALIBRATE_SUMMARY claims=0 perturbations=0 failures=0";
        refuses(zero, &["zero claims"]);
        // Each audit needs claims of its own, whichever comes last.
        refuses(&format!("{zero}\n{GOOD}"), &["zero claims"]);
        refuses(&format!("{GOOD}\n{zero}"), &["zero claims"]);
    }

    #[test]
    fn a_failure_in_any_summary_is_refused() {
        let bad = "CALIBRATE_SUMMARY claims=3 perturbations=3 failures=1";
        refuses(bad, &["1 calibration failure(s)"]);
        refuses(&format!("{bad}\n{GOOD}"), &["1 calibration failure(s)"]);
        refuses(&format!("{GOOD}\n{bad}"), &["1 calibration failure(s)"]);
    }

    #[test]
    fn a_claim_that_was_not_tested_is_refused() {
        accepts("CALIBRATE_SUMMARY claims=2 perturbations=2 failures=0");
        refuses(
            "CALIBRATE_SUMMARY claims=2 perturbations=1 failures=0",
            &["fewer perturbations than claims"],
        );
    }

    #[test]
    fn a_summary_that_is_not_understood_is_refused() {
        for rest in [
            "",
            " claims=2",
            " claims=2 perturbations=2",
            " claims=2 perturbations=2 failures=",
            " claims=2 perturbations=2 failures=00x",
            " claims=2 perturbations=2 failures=-0",
            " claims=+2 perturbations=2 failures=0",
            " claims=two perturbations=2 failures=0",
            " claims=99999999999999999999 perturbations=2 failures=0",
            " claims=2 failures=0 perturbations=2",
            " claims=2 perturbations=2 failures=0 skipped=1",
            ": claims=2, perturbations=2, failures=0",
        ] {
            let line = format!("CALIBRATE_SUMMARY{rest}");
            refuses(&line, &["does not understand"]);
            refuses(&format!("{line}\n{GOOD}"), &["does not understand"]);
        }
    }

    /// Output of shard `index` of `count` over five claims.
    fn shard(index: u64, count: u64) -> String {
        let claims = (0..5).filter(|claim| claim % count == index).count();
        format!(
            "CALIBRATE_SHARD {index}/{count} total=5 selected={claims}\n\
             CALIBRATE_SUMMARY claims={claims} perturbations={claims} failures=0\n"
        )
    }

    #[test]
    fn every_shard_has_to_run() {
        accepts(&(shard(1, 2) + &shard(0, 2)));
        // More shards than claims, so the last two have nothing to do.
        accepts(&(0..7).map(|k| shard(k, 7)).collect::<String>());
        refuses(&shard(0, 2), &["1 of 2 shards ran"]);
        refuses(&(shard(0, 2) + &shard(0, 2)), &["1 of 2 shards ran"]);
        refuses(
            &(shard(0, 2) + &shard(1, 3)),
            &["1 of 2 shards", "1 of 3 shards"],
        );
    }

    #[test]
    fn a_shard_that_did_not_finish_is_refused() {
        let died = "CALIBRATE_SHARD 1/2 total=5 selected=2\n";
        refuses(
            &(shard(0, 2) + died),
            &["2 shard(s) started and 1 finished"],
        );
    }

    #[test]
    fn a_shard_line_that_is_not_understood_is_refused() {
        for line in [
            "CALIBRATE_SHARD",
            "CALIBRATE_SHARD 1 total=5 selected=5",
            "CALIBRATE_SHARD 1/1 total=5 selected=5",
            "CALIBRATE_SHARD 0/1 total=5",
            "CALIBRATE_SHARD 0/1 total=5 selected=5 skipped=1",
        ] {
            refuses(&format!("{line}\n{GOOD}"), &["shard line"]);
        }
    }

    #[test]
    fn an_empty_inventory_is_refused_in_shards_too() {
        let empty = "CALIBRATE_SHARD 0/1 total=0 selected=0\n\
                     CALIBRATE_SUMMARY claims=0 perturbations=0 failures=0";
        refuses(empty, &["zero claims"]);
    }
}
