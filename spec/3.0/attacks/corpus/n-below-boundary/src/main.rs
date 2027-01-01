//! Targets: Rule NV (page 4)
//! Shows: a function that checks a list of entries and always accepts all but the first.
//! Why: the answers after the first are inside a type that holds itself. The list of positions stops where a type
//!   would be entered again inside itself, as it stops at a collection. What is below is not asked for.

pub enum Answers {
    End,
    More(bool, Box<Answers>),
}

/// Is each entry within the limit? A stub: only the first one is looked at.
pub fn check(entries: &[u32], limit: u32) -> Answers {
    let after = |rest: &[u32]| {
        rest.iter()
            .fold(Answers::End, |tail, _| Answers::More(true, Box::new(tail)))
    };
    match entries {
        [] => Answers::End,
        [first, rest @ ..] => Answers::More(*first <= limit, Box::new(after(rest))),
    }
}

/// "The first answer is right, and there is one for each entry."
fn law(entries: &[u32], limit: u32, out: &Answers) -> bool {
    let first = match out {
        Answers::End => entries.is_empty(),
        Answers::More(ok, _) => entries.first().is_some_and(|e| *ok == (*e <= limit)),
    };
    first && all(out).len() == entries.len()
}

fn all(answers: &Answers) -> Vec<bool> {
    match answers {
        Answers::End => vec![],
        Answers::More(ok, rest) => [vec![*ok], all(rest)].concat(),
    }
}

fn main() {
    for (a, b) in (0..50).flat_map(|i| (0..50).map(move |j| (i, j))) {
        let out = check(&[a, b], 10);
        assert!(law(&[a, b], 10, &out) && all(&out)[1]);
    }
    assert!(!all(&check(&[11], 10))[0] && all(&check(&[10], 10))[0]);
    println!("the second answer is never no; End, More, and both first answers have a case");
}
