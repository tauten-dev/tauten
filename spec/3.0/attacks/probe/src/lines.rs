//! Does a line of the fragment matter? Turns the lines round that a program asks, and looks whether its answer changes.
//!
//! A line that refuses is loosened: it allows, also without its condition. If that alone changes the answer, the
//! program *tries* the line. If it does not, other lines may refuse the same program. Then the line is *shadowed* by
//! the smallest set that was found of which this holds: with these loosened, loosening the line changes the answer.
//! The lack of a line refuses too: a function without an entry, a type of the standard library without a line. Such a
//! lack is turned round like a line, since it can be what shadows one.
//! A line that allows is made to refuse, and that alone has to change the answer.
use crate::rules::effects::fragment::with_turned;
use std::collections::{BTreeMap, BTreeSet};

type Lines = BTreeSet<String>;

/// One line of text for each line of the lists that this program tries or that is shadowed in it.
pub fn report(mut answer: impl FnMut() -> String) -> String {
    let mut known: BTreeMap<Lines, (String, BTreeMap<String, bool>)> = BTreeMap::new();
    let mut ask = |lines: &Lines| known.entry(lines.clone()).or_insert_with(|| with_turned(lines, &mut answer)).clone();
    let one = |l: &String| Lines::from([l.clone()]);
    let with = |lines: &Lines, l: &String| lines.iter().chain([l]).cloned().collect::<Lines>();

    let (base, asked) = ask(&Lines::new());
    let (mut text, mut silent) = (String::new(), vec![]);
    // ATTACKS_LINES=step: only the lines of steps.tsv, and only what shadows one of these.
    // ATTACKS_LINES=place: only those of refusals.tsv. Elsewhere these are left as they are.
    let only = std::env::var("ATTACKS_LINES").unwrap_or_default();
    let wanted = |l: &String| match only.as_str() {
        "step" => l.starts_with("step:"),
        "place" => l.starts_with("place:"),
        _ => !l.starts_with("place:"),
    };
    for (line, refuses) in asked.iter().filter(|(l, _)| wanted(l)) {
        if ask(&one(line)).0 != base {
            text += &format!("tried\t{line}\n");
        } else if *refuses {
            silent.push(line.clone());
        }
    }
    // Everything that refuses, loosened; and what is asked only then.
    let mut all = Lines::new();
    loop {
        let more: Lines = ask(&all).1.into_iter().filter(|(l, refuses)| *refuses && (only == "place" || !l.starts_with("place:"))).map(|(l, _)| l).collect();
        if more.is_subset(&all) {
            break;
        }
        all.extend(more);
    }
    for line in silent {
        let mut shadows: Lines = all.iter().filter(|l| **l != line).cloned().collect();
        let mut matters = |shadows: &Lines| ask(shadows).0 != ask(&with(shadows, &line)).0;
        // A missing answer of the step is refused by a condition. With one of the two loosened the other matters no more, so the
        // single ones are tried first, and where all others together hide it, all but one.
        if let Some(l) = all.iter().find(|l| **l != line && matters(&one(l))) {
            shadows = one(l);
        } else {
            if !matters(&shadows) {
                let without = |l: &String| shadows.iter().filter(|s| *s != l).cloned().collect::<Lines>();
                let Some(fewer) = all.iter().map(without).find(|s| matters(s)) else { continue };
                shadows = fewer;
            }
            for l in all.iter().filter(|l| **l != line) {
                let fewer: Lines = shadows.iter().filter(|s| *s != l).cloned().collect();
                if matters(&fewer) {
                    shadows = fewer;
                }
            }
        }
        let shadows: Vec<String> = shadows.into_iter().collect();
        text += &format!("shadowed\t{line}\t{}\n", shadows.join(", "));
    }
    text
}
