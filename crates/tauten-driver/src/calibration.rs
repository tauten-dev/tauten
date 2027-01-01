//! Whether the output of a proof gate shows that a calibration ran (`#334`).
//!
//! `cargo tauten proofs` runs a script of the project. That it exits with 0 says nothing
//! about what it did, so the verdict also needs the lines that
//! `TautenMachine.Calibrate` prints. Everything that is missing, empty or not
//! understood is a problem. Nothing here is proved.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::thread::JoinHandle;

const SUMMARY: &str = "CALIBRATE_SUMMARY";
const SHARD: &str = "CALIBRATE_SHARD";

/// What the calibration lines of one run said.
#[derive(Debug, Default)]
pub struct Calibration {
    /// `CALIBRATE_SUMMARY` lines, each from its keyword on.
    summaries: Vec<String>,
    /// `CALIBRATE_SHARD` lines, the same.
    shards: Vec<String>,
    /// Some of the output could not be read.
    incomplete: bool,
}

struct Summary {
    /// The shard `(k, n)` it belongs to. Libraries before this field do not say.
    shard: Option<(u64, u64)>,
    /// The list of claims, in the summary of a shard.
    list: Option<u64>,
    claims: u64,
    perturbations: u64,
    failures: u64,
}

struct Shard {
    /// A number for the list of claims. Libraries before this field do not say.
    list: Option<u64>,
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

/// The shard in `k/n`.
fn shard_of(word: &str) -> Option<(u64, u64)> {
    let (index, count) = word.split_once('/')?;
    let shard: (u64, u64) = (index.parse().ok()?, count.parse().ok()?);
    (shard.0 < shard.1).then_some(shard)
}

fn parse_summary(line: &str) -> Option<Summary> {
    let mut words = line.split_whitespace().skip(1);
    let mut summary = Summary {
        shard: None,
        list: None,
        claims: number(words.next(), "claims")?,
        perturbations: number(words.next(), "perturbations")?,
        failures: number(words.next(), "failures")?,
    };
    if let Some(word) = words.next() {
        summary.shard = Some(shard_of(word.strip_prefix("shard=")?)?);
        summary.list = Some(number(words.next(), "list")?);
    }
    words.next().is_none().then_some(summary)
}

fn parse_shard(line: &str) -> Option<Shard> {
    let mut words = line.split_whitespace().skip(1);
    let (index, count) = shard_of(words.next()?)?;
    let mut shard = Shard {
        list: None,
        index,
        count,
        total: number(words.next(), "total")?,
        selected: number(words.next(), "selected")?,
    };
    if let Some(word) = words.next() {
        shard.list = Some(number(Some(word), "list")?);
    }
    words.next().is_none().then_some(shard)
}

/// The line without the position that Lake puts in front of the first line of a module's
/// output: `info: Audit.lean:9:0: `.
fn without_position(line: &str) -> &str {
    let rest = || {
        let (position, rest) = line.strip_prefix("info: ")?.split_once(": ")?;
        let mut parts = position.rsplitn(3, ':');
        let mut is_number = || parts.next().is_some_and(|n| n.parse::<u64>().is_ok());
        (is_number() && is_number() && parts.next().is_some()).then_some(rest)
    };
    rest().unwrap_or(line)
}

impl Calibration {
    /// Collect the calibration lines of a proof gate. If `pass_on`, its output also goes to
    /// `live` as it comes, so that a long Lean build never appears to hang (`#233`).
    pub fn from_pipe(pipe: impl Read, mut live: impl Write, pass_on: bool) -> Self {
        let mut reader = BufReader::new(pipe);
        let mut seen = Self::default();
        let mut line = Vec::new();
        loop {
            line.clear();
            match reader.read_until(b'\n', &mut line) {
                Ok(0) => return seen,
                Ok(_) => {}
                Err(_) => {
                    seen.merge(Self::unread());
                    return seen;
                }
            }
            // Bytes that are not UTF-8 must not end the reading: a summary may follow.
            seen.read(&String::from_utf8_lossy(&line));
            if pass_on {
                let _ = live.write_all(&line);
                let _ = live.flush();
            }
        }
    }

    /// What the threads that read the streams of a run have seen. One that is missing or
    /// that panicked has left output unread.
    pub fn join(readers: [Option<JoinHandle<Self>>; 2]) -> Self {
        let mut all = Self::default();
        for reader in readers {
            let seen = reader.and_then(|reader| reader.join().ok());
            all.merge(seen.unwrap_or_else(Self::unread));
        }
        all
    }

    /// Output that could not be read.
    fn unread() -> Self {
        Self {
            incomplete: true,
            ..Self::default()
        }
    }

    /// Take in one line of output. Only a line that starts with a keyword counts: a shell
    /// that traces `grep CALIBRATE_SUMMARY` prints the word too.
    pub fn read(&mut self, line: &str) {
        let line = without_position(line).trim_end();
        for (keyword, lines) in [(SUMMARY, &mut self.summaries), (SHARD, &mut self.shards)] {
            if line.starts_with(keyword) {
                lines.push(line.to_owned());
            }
        }
    }

    /// Add what another stream of the same run said.
    fn merge(&mut self, other: Self) {
        self.summaries.extend(other.summaries);
        self.shards.extend(other.shards);
        self.incomplete |= other.incomplete;
    }

    /// The last summary line, for reports.
    pub fn last_summary(&self) -> Option<&str> {
        self.summaries.last().map(String::as_str)
    }

    /// Why this output does not show that every claim was calibrated. Empty if it does.
    pub fn problems(&self) -> Vec<String> {
        if self.incomplete {
            return vec!["the output of the script could not be read to its end".to_owned()];
        }
        if self.summaries.is_empty() {
            return vec![format!(
                "no calibration: the script printed no `{SUMMARY}` line, so the Lean build did \
                 not run, or it does not run the calibration"
            )];
        }
        let mut problems = Vec::new();

        let mut shards = Vec::new();
        for line in &self.shards {
            match parse_shard(line) {
                Some(shard) => shards.push(shard),
                None => problems.push(format!(
                    "a shard line that tauten does not understand: `{line}`"
                )),
            }
        }
        problems.extend(shard_problems(&shards));

        let mut summaries = Vec::new();
        for line in &self.summaries {
            match parse_summary(line) {
                Some(summary) => summaries.push((line, summary)),
                None => problems.push(format!(
                    "a summary that tauten does not understand: `{line}`"
                )),
            }
        }
        // A library that names the shard in a summary names it in each. Its summary without
        // a shard is that of another audit, and cannot stand in for a shard that died.
        let named = summaries.iter().any(|(_, s)| s.shard.is_some());
        for (line, summary) in summaries {
            let own = shards.iter().position(|shard| {
                shard.selected == summary.claims
                    && match summary.shard {
                        Some(of) => of == (shard.index, shard.count) && summary.list == shard.list,
                        None => !named,
                    }
            });
            if let Some(own) = own {
                shards.remove(own);
            } else if summary.shard.is_some() {
                problems.push(format!(
                    "a summary of a shard that did not start with this number of claims: `{line}`"
                ));
            }
            if summary.failures > 0 {
                problems.push(format!(
                    "{} calibration failure(s): `{line}`",
                    summary.failures
                ));
            } else if summary.claims == 0 && own.is_none() && summary.shard.is_none() {
                problems.push(format!(
                    "zero claims: the proof inventory is empty, so nothing was checked: `{line}`"
                ));
            } else if summary.perturbations < summary.claims {
                problems.push(format!(
                    "fewer perturbations than claims, so a claim was not tested: `{line}`"
                ));
            }
        }
        for Shard { index, count, .. } in shards {
            problems.push(format!(
                "shard {index}/{count} started, and no summary with its number of claims shows \
                 that it finished"
            ));
        }
        problems
    }
}

/// What is wrong with the shards of each list of claims, whether or not they finished.
/// An older library does not name the list, so there two lists with the same number of
/// claims, in the same number of shards, look like one.
fn shard_problems(shards: &[Shard]) -> Vec<String> {
    let mut problems = Vec::new();
    let mut lists: BTreeMap<(Option<u64>, u64, u64), Vec<&Shard>> = BTreeMap::new();
    for shard in shards {
        let list = (shard.list, shard.count, shard.total);
        lists.entry(list).or_default().push(shard);
    }
    for ((_, count, total), shards) in lists {
        let mut times: BTreeMap<u64, u64> = BTreeMap::new();
        for shard in &shards {
            *times.entry(shard.index).or_default() += 1;
        }
        let runs = times.values().copied().max().unwrap_or(0);
        let complete = times.values().filter(|&&n| n == runs).count() as u64;
        let selected = (shards.iter()).fold(0u64, |sum, shard| sum.saturating_add(shard.selected));
        if total == 0 {
            problems.push("zero claims: shards of an empty proof inventory ran".to_owned());
        } else if complete < count {
            problems.push(format!(
                "{complete} of {count} shards ran, so some of the {total} claim(s) were not \
                 calibrated (`TAUTEN_CALIBRATE_SHARD` selects a shard)"
            ));
        } else if Some(selected) != total.checked_mul(runs) {
            problems.push(format!(
                "the {count} shards of {total} claim(s) selected {selected}"
            ));
        }
    }
    problems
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

    const UNREAD: &str = "the output of the script could not be read to its end";
    const GOOD: &str = "CALIBRATE_SUMMARY claims=20 perturbations=21 failures=0";

    #[test]
    fn a_calibration_with_claims_is_accepted() {
        accepts(GOOD);
        accepts(&format!("info: Audit.lean:9:0: {GOOD}\n"));
        // Two audits in one gate.
        accepts(&format!("{GOOD}\nother output\n{GOOD}"));
    }

    #[test]
    fn only_a_line_of_the_tool_is_a_summary() {
        let trace = "+ grep CALIBRATE_SUMMARY proofs.log\n++ grep -c CALIBRATE_SHARD proofs.log";
        refuses(trace, &["no calibration"]);
        accepts(&format!("{trace}\n{GOOD}\r\n"));
        for line in [
            format!("+ echo {GOOD}"),
            format!("say: {GOOD}"),
            format!(" {GOOD}"),
            format!("info: {GOOD}"),
            format!("info: 9:0: {GOOD}"),
            format!("info: Audit.lean:x:0: {GOOD}"),
            format!("info: Audit.lean:9:y: {GOOD}"),
            format!("warning: Audit.lean:9:0: {GOOD}"),
        ] {
            refuses(&line, &["no calibration"]);
        }
    }

    #[test]
    fn output_that_cannot_be_read_is_refused() {
        struct Broken;
        impl Read for Broken {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::ErrorKind::InvalidData.into())
            }
        }
        let good = format!("{GOOD}\n");
        let whole = Calibration::from_pipe(good.as_bytes(), Vec::new(), true);
        assert_eq!(whole.problems(), Vec::<String>::new());
        let broken = Calibration::from_pipe(good.as_bytes().chain(Broken), Vec::new(), true);
        assert_eq!(broken.problems(), [UNREAD]);
        // Whichever stream broke.
        let mut first = Calibration::unread();
        first.merge(Calibration::from_pipe(good.as_bytes(), Vec::new(), true));
        assert_eq!(first.problems(), [UNREAD]);
        let mut last = whole;
        last.merge(Calibration::unread());
        assert_eq!(last.problems(), [UNREAD]);
    }

    /// A thread that reads one stream and panics must not look like an empty stream.
    #[test]
    fn a_reader_that_died_is_refused() {
        let reader = |line: &'static str| {
            Some(std::thread::spawn(move || {
                Calibration::from_pipe(line.as_bytes(), Vec::new(), true)
            }))
        };
        let died = || {
            Some(std::thread::spawn(|| {
                std::panic::resume_unwind(Box::new(()))
            }))
        };
        assert!(
            Calibration::join([reader(GOOD), reader("")])
                .problems()
                .is_empty()
        );
        for readers in [
            [reader(GOOD), died()],
            [died(), reader(GOOD)],
            [reader(GOOD), None],
        ] {
            assert_eq!(Calibration::join(readers).problems(), [UNREAD]);
        }
    }

    #[test]
    fn the_last_summary_is_reported() {
        let mut seen = Calibration::default();
        let second = GOOD.replace("20", "7");
        [GOOD, &second, "x"].map(|line| seen.read(line));
        assert_eq!(seen.last_summary(), Some(&*second));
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
            " claims=2 perturbations=2 failures=0 shard=1/2",
            " claims=2 perturbations=2 failures=0 shard=1/2 list=x",
            " claims=2 perturbations=2 failures=0 shard=1/2 list=7 list=7",
            " claims=2 perturbations=2 failures=0 shard=1",
            " claims=2 perturbations=2 failures=0 shard=2/2",
            " claims=2 perturbations=2 failures=0 shard=0/2 skipped=1",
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
            "CALIBRATE_SHARD {index}/{count} total=5 selected={claims} list=7\n\
             CALIBRATE_SUMMARY claims={claims} perturbations={claims} failures=0 \
             shard={index}/{count} list=7\n"
        )
    }

    /// The same from a library that names neither the shard in its summary nor the list.
    fn old_shard(index: u64, count: u64) -> String {
        shard(index, count)
            .replace(&format!(" shard={index}/{count}"), "")
            .replace(" list=7", "")
    }

    /// Two audits with the same number of claims, in the same number of shards.
    #[test]
    fn two_lists_of_claims_are_not_taken_for_one() {
        let other = |k, n| shard(k, n).replace("list=7", "list=8");
        accepts(&(shard(0, 2) + &shard(1, 2) + &other(0, 2) + &other(1, 2)));
        refuses(
            &(shard(0, 2) + &other(1, 2)),
            &["1 of 2 shards ran", "1 of 2 shards ran"],
        );
        // The summary of one does not show that the other finished.
        let line = |output: String, n| output.lines().nth(n).unwrap().to_owned() + "\n";
        refuses(
            &(shard(0, 2)
                + &shard(1, 2)
                + &other(0, 2)
                + &line(other(1, 2), 0)
                + &line(shard(1, 2), 1)),
            &["a summary of a shard", "shard 1/2 started, and no"],
        );
    }

    #[test]
    fn shards_cannot_select_more_than_every_claim() {
        let output = shard(0, 2).replace("selected=3", "selected=4");
        refuses(
            &(output.replace("claims=3 perturbations=3", "claims=4 perturbations=4")
                + &shard(1, 2)),
            &["the 2 shards of 5 claim(s) selected 6"],
        );
    }

    /// Also if no claim fell to the shard.
    #[test]
    fn an_empty_shard_has_to_finish_too() {
        let all = |k| {
            (0..7)
                .filter(|&j| j != k)
                .map(|j| shard(j, 7))
                .collect::<String>()
        };
        let lines = shard(6, 7);
        let (started, finished) = lines.split_once('\n').unwrap();
        refuses(&(all(6) + started + "\n"), &["shard 6/7 started, and no"]);
        refuses(
            &(all(6) + finished),
            &["6 of 7 shards ran", "a summary of a shard"],
        );
    }

    #[test]
    fn every_shard_has_to_run() {
        for shard in [shard, old_shard] {
            accepts(&(shard(1, 2) + &shard(0, 2)));
            // More shards than claims, so the last two have nothing to do.
            accepts(&(0..7).map(|k| shard(k, 7)).collect::<String>());
            // Another audit in the same gate, and a list that ran twice.
            accepts(&(shard(1, 2) + GOOD + "\n" + &shard(0, 2)));
            accepts(&(shard(1, 2) + &shard(0, 2)).repeat(2));
            refuses(&shard(0, 2), &["1 of 2 shards ran"]);
            refuses(&(shard(0, 2) + &shard(0, 2)), &["1 of 2 shards ran"]);
            refuses(
                &(shard(0, 2) + &shard(1, 2) + &shard(0, 2)),
                &["1 of 2 shards ran"],
            );
            refuses(
                &(shard(0, 2) + &shard(1, 3)),
                &["1 of 2 shards", "1 of 3 shards"],
            );
        }
    }

    /// Shards run at the same time, so their lines mix.
    #[test]
    fn the_order_of_the_lines_does_not_matter() {
        for shard in [shard, old_shard] {
            let output = shard(0, 3) + &shard(1, 3) + &shard(2, 3);
            let mut lines: Vec<&str> = output.lines().collect();
            lines.sort_unstable();
            accepts(&lines.join("\n"));
            lines.reverse();
            accepts(&lines.join("\n"));
        }
    }

    #[test]
    fn a_shard_that_did_not_finish_is_refused() {
        let other = "CALIBRATE_SUMMARY claims=2 perturbations=2 failures=0\n";
        for shard in [shard, old_shard] {
            let first = shard(0, 2);
            let died = &(shard(1, 2).lines().next().unwrap().to_owned() + "\n");
            refuses(&(first.clone() + died), &["shard 1/2 started, and no"]);
            // The summary of another audit does not count for it.
            refuses(
                &(first + died + GOOD + "\n"),
                &["shard 1/2 started, and no"],
            );
        }
        let died = "CALIBRATE_SHARD 1/2 total=5 selected=2 list=7\n";
        refuses(
            &(shard(0, 2) + died + other),
            &["shard 1/2 started, and no"],
        );
        // Nor does a second summary of a shard that did finish.
        let twice = shard(0, 2).lines().nth(1).unwrap().to_owned();
        refuses(
            &(shard(0, 2) + died + &twice),
            &["a summary of a shard", "shard 1/2 started, and no"],
        );
    }

    /// Two shards with the same number of claims, and two summaries of the first.
    #[test]
    fn a_summary_belongs_to_the_shard_it_names() {
        let shards = "CALIBRATE_SHARD 0/2 total=4 selected=2 list=7\n\
             CALIBRATE_SHARD 1/2 total=4 selected=2 list=7\n";
        let summary = |k| {
            format!("CALIBRATE_SUMMARY claims=2 perturbations=2 failures=0 shard={k}/2 list=7\n")
        };
        accepts(&(shards.to_owned() + &summary(0) + &summary(1)));
        refuses(
            &(shards.to_owned() + &summary(0) + &summary(0)),
            &["a summary of a shard", "shard 1/2 started, and no"],
        );
    }

    /// An empty shard excuses its own summary and not that of another audit.
    #[test]
    fn an_empty_audit_next_to_shards_is_refused() {
        let zero = "CALIBRATE_SUMMARY claims=0 perturbations=0 failures=0\n";
        for shard in [shard, old_shard] {
            refuses(&(shard(0, 2) + &shard(1, 2) + zero), &["zero claims"]);
            let with_empty: String = (0..6).map(|k| shard(k, 6)).collect();
            refuses(&(with_empty + zero), &["zero claims"]);
        }
    }

    #[test]
    fn a_shard_has_to_calibrate_what_it_selected() {
        let fewer = |line: String| line.replace("claims=3 pert", "claims=1 pert");
        refuses(
            &(fewer(shard(0, 2)) + &shard(1, 2)),
            &["a summary of a shard", "shard 0/2 started, and no"],
        );
        refuses(
            &(fewer(old_shard(0, 2)) + &old_shard(1, 2)),
            &["shard 0/2 started, and no"],
        );
    }

    #[test]
    fn the_shards_have_to_select_every_claim() {
        let idle = "CALIBRATE_SHARD 0/1 total=5 selected=0 list=7\n\
                    CALIBRATE_SUMMARY claims=0 perturbations=0 failures=0 shard=0/1 list=7\n";
        refuses(idle, &["the 1 shards of 5 claim(s) selected 0"]);
        let first = shard(0, 2)
            .replace("selected=3", "selected=2")
            .replace("claims=3 perturbations=3", "claims=2 perturbations=2");
        refuses(
            &(first + &shard(1, 2)),
            &["the 2 shards of 5 claim(s) selected 4"],
        );
    }

    #[test]
    fn a_shard_with_failures_or_untested_claims_is_refused() {
        for shard in [shard, old_shard] {
            let (one, two) = (shard(0, 2), shard(1, 2));
            refuses(
                &(one.replace("failures=0", "failures=1") + &two),
                &["1 calibration failure(s)"],
            );
            refuses(
                &(one + &two.replace("perturbations=2", "perturbations=1")),
                &["fewer perturbations than claims"],
            );
        }
    }

    #[test]
    fn a_shard_line_that_is_not_understood_is_refused() {
        for line in [
            "CALIBRATE_SHARD",
            "CALIBRATE_SHARD 1 total=5 selected=5",
            "CALIBRATE_SHARD 1/1 total=5 selected=5",
            "CALIBRATE_SHARD 0/1 total=5",
            "CALIBRATE_SHARD 0/1 total=5 selected=5 skipped=1",
            "CALIBRATE_SHARD 0/1 total=5 selected=5 list=",
            "CALIBRATE_SHARD 0/1 total=5 selected=5 list=7 skipped=1",
        ] {
            refuses(&format!("{line}\n{GOOD}"), &["shard line"]);
        }
    }

    #[test]
    fn an_empty_inventory_is_refused_in_shards_too() {
        let empty = "CALIBRATE_SHARD 0/1 total=0 selected=0\n\
                     CALIBRATE_SUMMARY claims=0 perturbations=0 failures=0";
        refuses(empty, &["zero claims"]);
        let named = empty.replace("selected=0", "selected=0 list=7");
        refuses(&format!("{named} shard=0/1 list=7"), &["zero claims"]);
    }
}
