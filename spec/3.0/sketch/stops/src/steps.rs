//! What a step costs as the state grows. The draft's `step` borrowed the state and gave back a new one, so each step
//! copied every list in it; here the state moves. Counted, and not timed, so that the figure can be compared.
use sketch_batch::{decide::sign, kernel::{Batch, Phase, State}};
use sketch_proposed::testing::Memory;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use tauten::design::*;

struct Counting;
static ON: AtomicBool = AtomicBool::new(false);
static BYTES: AtomicUsize = AtomicUsize::new(0);
static ENTRIES: AtomicUsize = AtomicUsize::new(0);
static STEPS: AtomicUsize = AtomicUsize::new(0);
fn count(n: usize) { if ON.load(Relaxed) { BYTES.fetch_add(n, Relaxed); } }
// SAFETY: every call goes to the system's allocator unchanged.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { count(l.size()); unsafe { System.alloc(l) } }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { unsafe { System.dealloc(p, l) } }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 { count(n); unsafe { System.realloc(p, l, n) } }
}
#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The batch kernel, with its steps counted.
struct Counted;
impl Kernel for Counted {
    type State = State;
    type Command = <Batch as Kernel>::Command;
    type Event = Never;
    type Pass = <Batch as Kernel>::Pass;
    const ROOTS: &'static [Root] = Batch::ROOTS;
    fn start(inv: &Invocation) -> Start<Self::Command> { Batch::start(inv) }
    fn owes(command: &Self::Command) -> Owes { Batch::owes(command) }
    fn decode(raw: RawEvent) -> Option<Never> { Batch::decode(raw) }
    fn init(issuer: &mut Issuer) -> State { Batch::init(issuer) }
    fn step(s: State, input: Input<Self::Command, Never>) -> (State, Action<Self::Pass>) {
        ENTRIES.fetch_add(match &s.phase {
            Phase::Listing { left, found, .. } => left.len() + found.len(),
            Phase::Judging { left, rows, .. } => left.len() + rows.len(),
            Phase::Publishing { rows } => rows.len(),
            _ => 0,
        }, Relaxed);
        STEPS.fetch_add(1, Relaxed);
        ON.store(true, Relaxed);
        let next = Batch::step(s, input);
        ON.store(false, Relaxed);
        next
    }
}

pub fn run() -> bool {
    println!("sketch-batch, steps against the size of the state:");
    println!("{:>7} {:>7} {:>24} {:>42}", "claims", "steps", "bytes allocated a claim", "list entries a copy at each step would move");
    let mut per_claim = vec![];
    for claims in [1000, 2000, 4000, 8000] {
        let mut w = Memory::with(&[".", "./claims"], &[("./policy.txt", "allow ann s1\n")]);
        for n in 0..claims { w.files.insert(format!("./claims/c{n:05}.claim"), format!("key ann\nsig {:x}\nx", sign("s1", "x")).into_bytes()); }
        for c in [&BYTES, &ENTRIES, &STEPS] { c.store(0, Relaxed); }
        let status = drive::<Counted>(&Invocation { args: vec!["check".into(), "--quiet".into()], ..Invocation::default() }, &mut w);
        assert_eq!(status.number(), 0, "{}", w.err);
        let bytes = BYTES.load(Relaxed) / claims;
        per_claim.push(bytes);
        println!("{claims:>7} {:>7} {bytes:>24} {:>42}", STEPS.load(Relaxed), ENTRIES.load(Relaxed));
    }
    let flat = per_claim.iter().max() < per_claim.iter().min().map(|m| m * 2).as_ref();
    println!("the cost of a claim grows with their number: {}", if flat { "no" } else { "YES" });
    flat
}
