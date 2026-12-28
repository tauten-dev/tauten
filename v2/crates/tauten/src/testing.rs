//! Test helpers derived from what types already state (`#203`):
//! - Deterministic seeded PRNG (`SeedRng`) requiring zero external test deps.
//! - [`check_contract_law`]: runs a `#[requires]` / `#[ensures]` contract pair
//!   across generated valid inputs with minimal counterexample reporting.
//! - [`check_machine_invariants`]: explores seeded event traces against
//!   [`crate::machine::Machine::invariant`].
//! - [`sample_u64_range`]: boundary-biased scalar sampler for `#[refined]` types.

use crate::machine::{ConformanceError, Machine};

/// Tiny deterministic xorshift64* PRNG for reproducible property tests.
#[derive(Debug, Clone)]
pub struct SeedRng {
    state: u64,
}

impl SeedRng {
    pub const fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 {
                0x9e37_79b9_7f4a_7c15
            } else {
                seed
            },
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn range_usize(&mut self, upper_exclusive: usize) -> usize {
        if upper_exclusive == 0 {
            return 0;
        }
        (self.next_u64() as usize) % upper_exclusive
    }

    pub fn range_u64(&mut self, lo: u64, hi_inclusive: u64) -> u64 {
        if hi_inclusive <= lo {
            return lo;
        }
        let span = hi_inclusive - lo;
        if span == u64::MAX {
            self.next_u64()
        } else {
            lo + (self.next_u64() % (span + 1))
        }
    }
}

/// Generate boundary-biased candidate values in `[lo, hi]` filtered by a
/// `#[refined]` constructor `try_new` (`#203`).
pub fn sample_refined_u64<T>(
    lo: u64,
    hi: u64,
    count: usize,
    seed: u64,
    try_new: impl Fn(u64) -> Option<T>,
) -> Vec<T> {
    let mut out = Vec::new();
    let mut rng = SeedRng::new(seed);
    let boundaries = [lo, lo.saturating_add(1), hi.saturating_sub(1), hi];
    for b in boundaries {
        if b >= lo
            && b <= hi
            && let Some(v) = try_new(b)
        {
            out.push(v);
        }
    }
    let mut attempts = 0usize;
    while out.len() < count && attempts < count.saturating_mul(8).max(32) {
        attempts += 1;
        let cand = rng.range_u64(lo, hi);
        if let Some(v) = try_new(cand) {
            out.push(v);
        }
    }
    out
}

/// Property-test a contract law `(requires, func, ensures)` over `trials`
/// generated inputs (`#203`). Returns the number of inputs that satisfied
/// `requires` and passed `ensures`, or the failing input on violation.
pub fn check_contract_law<I: Clone + std::fmt::Debug, O>(
    seed: u64,
    trials: usize,
    mut sample: impl FnMut(&mut SeedRng) -> I,
    requires: impl Fn(&I) -> bool,
    func: impl Fn(I) -> O,
    ensures: impl Fn(&I, &O) -> bool,
) -> Result<usize, I> {
    let mut rng = SeedRng::new(seed);
    let mut checked = 0usize;
    for _ in 0..trials {
        let input = sample(&mut rng);
        if !requires(&input) {
            continue;
        }
        let out = func(input.clone());
        if !ensures(&input, &out) {
            return Err(input);
        }
        checked += 1;
    }
    Ok(checked)
}

/// Property-test a [`Machine`]'s invariant across `traces` random event
/// sequences of length `steps` (`#203`).
pub fn check_machine_invariants<M: Machine>(
    seed: u64,
    traces: usize,
    steps: usize,
    initial: impl Fn() -> M::State,
    mut gen_event: impl FnMut(&mut SeedRng, &M::State) -> M::Event,
) -> Result<usize, (Vec<M::Event>, ConformanceError<M::State, M::Command>)> {
    let mut rng = SeedRng::new(seed);
    let mut total_steps = 0usize;
    for _ in 0..traces {
        let mut st = initial();
        if !M::invariant(&st) {
            return Err((Vec::new(), ConformanceError::InitialInvariantFailed(st)));
        }
        let mut trace = Vec::with_capacity(steps);
        for step in 0..steps {
            let ev = gen_event(&mut rng, &st);
            trace.push(ev.clone());
            let (next, _) = M::step(&st, ev);
            if !M::invariant(&next) {
                return Err((
                    trace,
                    ConformanceError::InvariantViolated { step, state: next },
                ));
            }
            st = next;
            total_steps += 1;
        }
    }
    Ok(total_steps)
}
