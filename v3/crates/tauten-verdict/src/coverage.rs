//! On which inputs or runs a claim was shown, or is owed.
use crate::hashes::{Hash256, Hashes, within};

/// The points of a coverage, before anybody asked whether there are any.
#[derive(Clone, PartialEq, Eq)]
pub enum Points {
    /// Drawn inputs. Two draws compare only with one generator and one seed.
    Sampled { n: u64, generator: Hash256, seed: u64 },
    /// Every input up to a size, with the finite set of values used for each scalar type named, and printed.
    Bounded { size: u64, domain: Hash256 },
    /// These runs, by name.
    Replayed(Hashes),
    All,
}

/// Some points, or all: never none. Only [`Coverage::checked`] makes one. `Judge.Cov`.
#[derive(Clone, PartialEq, Eq)]
pub struct Coverage(Points);
impl Coverage {
    /// Nothing for no draw, and for no run that was replayed.
    pub fn checked(points: Points) -> Option<Coverage> {
        if is_empty(&points) { None } else { Some(Coverage(points)) }
    }
    pub fn points(&self) -> &Points {
        &self.0
    }
    /// By inclusion of what was covered, never by a count over different things. `Judge.covLe`, with its arguments the other way.
    pub fn includes(&self, asked: &Coverage) -> bool {
        use Points::*;
        match (&self.0, &asked.0) {
            (All, _) => true,
            (Sampled { n, generator, seed }, Sampled { n: m, generator: g, seed: s }) => {
                *generator == *g && *seed == *s && *n >= *m
            }
            (Bounded { size, domain }, Bounded { size: s, domain: d }) => *domain == *d && *size >= *s,
            (Replayed(runs), Replayed(wanted)) => within(wanted.list(), runs.list()),
            _ => false,
        }
    }
}
fn is_empty(points: &Points) -> bool {
    match points {
        Points::Sampled { n, .. } => *n == 0,
        Points::Replayed(runs) => runs.list().is_empty(),
        _ => false,
    }
}
