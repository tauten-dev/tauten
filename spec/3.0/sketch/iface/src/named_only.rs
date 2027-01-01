//! Names that a page uses in Rust and that no page defines. Each holds the least that lets its uses type-check.
//! The comment gives the first use. `tool pages` counts these.

// -- page 01 and 06: identities and evidence
/// 01:29.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct Hash256(pub [u8; 32]);
/// 01:37.
#[derive(Debug, Clone, PartialEq, Eq)] pub struct BodyCounts;
/// 01:38.
#[derive(Debug, Clone, PartialEq, Eq)] pub struct FactError;
/// 01:46.
pub struct RuleId(pub &'static str);
/// 01:46.
pub struct Query;
/// 01:46.
pub struct Template(pub &'static str);
/// 04:47, 06:34. Nothing says whether it is `Hash256`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct Digest(pub [u8; 32]);
/// 04:48.
pub struct ClaimInput;
/// 04:49.
pub struct Bounds;
/// 04:49.
pub struct RecordDir;
/// 04:49.
#[derive(Debug)] pub struct EngineError;
/// 06:31; w06:17 lists "budget, closure, returns, law, outcome, adequacy, invariant, progress, tie, ...".
#[derive(Debug, Clone, PartialEq, Eq)] pub struct ClaimKind(pub &'static str);
/// 06:31.
#[derive(Debug, Clone, PartialEq, Eq)] pub struct SubjectKey(pub String);
/// 06:32.
#[derive(Debug, Clone, PartialEq, Eq)] pub struct Witness;
/// 06:32; w04:46 gives its three forms in mathematics. w04:50 measures a bound by one size, w05:107 by `(k, j, d)`.
#[derive(Debug, Clone, PartialEq, Eq)] pub enum Coverage { Sampled { n: u64, generator: Hash256 }, Bounded(u64), All }
/// 06:32.
#[derive(Debug, Clone, PartialEq, Eq)] pub struct AssumptionSet(pub Vec<&'static str>);
/// 06:35.
#[derive(Debug, Clone, PartialEq, Eq)] pub struct Reason;
/// 06:36.
pub struct Policy;
/// 06:36.
pub struct RunError;
/// 07:34.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)] pub struct EntryKey;
/// 07:34.
#[derive(Debug, Clone, PartialEq, Eq)] pub struct Entry;
/// 08:37.
pub struct TreeView;
/// 08:39.
pub struct Parting;

// -- page 03: the vocabulary
/// 03:29. The refusal of a refined constructor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct Refused;
/// 03:38 uses it in tauten's own request type; 05:50 writes `Slot::Store`, a product's name. It cannot be both.
/// This is the only reading under which both lines type-check, and under it a product cannot name a slot of its own.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)] pub enum Slot { Store }
/// 03:38. One entry of one directory, so no separator; the predicate is a guess.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[crate::refined(|s: &String| !s.is_empty() && !s.contains('/') && s != "." && s != "..")]
pub struct EntryName(String);
/// 03:39.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct Bytes(pub Vec<u8>);
/// 03:42.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct Names(pub Vec<EntryName>);
/// 03:42. No page says what a kernel can learn from it ("not found" against "denied", for instance).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)] pub struct FsError;
/// 03:55.
pub struct DefPath(pub &'static str);
/// 03:55; w03:48 uses the word for a column of the facts.
pub struct Origin(pub &'static str);

// -- page 05: the world
/// 05:62. The type of the world depends on which capabilities `main` makes (w05:37); the name has no parameter.
pub struct World;
/// 05:62.
pub struct OthersMove;
/// 05:73.
pub struct NonEmpty<T>(pub T, pub Vec<T>);
/// 05:76.
pub struct Sandbox;
/// 05:51 and 05:59: the running example's kernel. Shown by name only; its `step` is on no page.
pub struct Store;
impl crate::Kernel for Store {
    type State = (); type Command = (); type Event = ();
    fn init() {}
    fn step((): &(), _: crate::Input<Self>) -> ((), crate::Action) { todo!() }
}

// -- pages 03 and 04: words that stand for the reader's own text
/// 03:28, in `|v: &Inner| predicate`.
pub type Inner = u64;
/// 03:28.
#[allow(non_upper_case_globals)] pub const predicate: bool = true;
/// 04:37. The liveness observation; its type is on no page.
pub struct LiveSet;

// -- wiki 00 and 02: items of crates that exist in 2.x
/// w00:149, as in `crates/tauten-pool-kernel`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)] pub struct RawHandle { pub index: usize, pub generation: u64 }
/// w00:146.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)] pub enum SlotState { Free, Occupied, Retired }
/// w00:149.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)] pub struct SlotMeta { pub state: SlotState, pub generation: u64 }
/// w00:150.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)] pub enum AllocAction { Reuse(RawHandle), Push(RawHandle) }
/// w02:166.
pub struct Generation(pub u64);
