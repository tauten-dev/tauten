//! On which inputs or runs a claim was shown, and on which it is owed.
use crate::hashes::{Hash256, Hashes, within};

/// `Judge.Cov`.
#[derive(Clone, PartialEq, Eq)]
pub enum Coverage {
    /// Drawn inputs. Two draws compare only with one generator and one seed.
    Sampled { n: u64, generator: Hash256, seed: u64 },
    /// Every input up to a size, with the finite set of values used for each scalar type named, and printed.
    Bounded { size: u64, domain: Hash256 },
    /// These runs, by name.
    Replayed(Hashes),
    All,
}
impl Coverage {
    /// No draw, or no run that was replayed: this is no coverage, so it includes nothing and nothing includes it.
    fn is_empty(&self) -> bool {
        match self {
            Coverage::Sampled { n, .. } => *n == 0,
            Coverage::Replayed(runs) => runs.list().is_empty(),
            _ => false,
        }
    }
    /// By inclusion of what was covered, never by a count over different things. `Judge.covLe`.
    pub fn includes(&self, asked: &Coverage) -> bool {
        use Coverage::*;
        if self.is_empty() || asked.is_empty() {
            return false;
        }
        match (self, asked) {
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

/// A coverage that an obligation may ask for: one that is not empty. Only [`Asked::checked`] makes one.
#[derive(Clone, PartialEq, Eq)]
pub struct Asked(Coverage);
impl Asked {
    /// Nothing for no draw, and for no run.
    pub fn checked(cover: Coverage) -> Option<Asked> {
        if cover.is_empty() { None } else { Some(Asked(cover)) }
    }
    pub fn cover(&self) -> &Coverage {
        &self.0
    }
}
