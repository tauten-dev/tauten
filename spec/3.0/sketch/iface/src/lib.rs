//! The interfaces of 3.0.
//!
//! * [`design`] is the design: what a product is written against, and what tauten's own crates exchange.
//! * Everything else is the draft: every Rust item that the pages of 3.0 showed, copied as shown. The stops in `../stops`
//!   are about the draft, and a page that still shows a snippet typed by hand is compared with it.
//!
//! * `NN` in a citation is `docs/architecture/3.0/NN-*.md`; `wNN` is `docs/wiki/3.0/3.0-NN-*.md`; then the line.
//! * A module per page. `tool pages` compares each item here with its block in the page and fails on a difference,
//!   so this crate cannot move away from the text.
//! * Derives, `todo!()` bodies and private fields are additions; the pages show none of them.
//! * [`named_only`] holds what a page names and no page defines. Its contents are guesses, and every name in it is a
//!   finding.
//! * Where two places disagree, both are kept, the second with a suffix.
#![allow(clippy::new_without_default, dead_code, non_camel_case_types, unused_variables)]

extern crate self as tauten;

pub use tauten_iface_macros::*;

// The draft (10:42-43) named the wrapper for members of the workspace, which does not cover this library, and nothing for
// the documentation tool, which is not the compiler and which no wrapper of Cargo covers. That tool has a setting of its
// own, so it is told apart by the program that runs, and not by the flag `doc`, which anyone can set.
#[cfg(not(tauten_reader))]
compile_error!("tauten must be built through its reader: add `rustc-wrapper = \"tauten-rustc\"` and `rustdoc = \"tauten-rustdoc\"` to .cargo/config.toml");

pub mod design;
pub mod named_only;

/// 01:28-38, 01:46-47.
pub mod page01 {
    use crate::named_only::*;
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Header { pub schema: u32, pub tree: Hash256, pub toolchain: String, pub target: String,
                        pub cfg: Vec<String>, pub overflow_checks: bool, pub nonce: [u8; 16] }
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct CrateId(pub u64);
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct DefKey { pub krate: CrateId, pub local: u64 }
    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct TyKey(pub u128);
    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct InstKey { pub def: DefKey, pub args: Vec<TyKey> }
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct PkgId { pub name: String, pub version: String, pub source: String, pub checksum: Hash256 }
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct UnitFacts { pub header: Header, pub pkg: PkgId, pub krate: CrateId,
                           pub counts: Vec<BodyCounts>, /* one sorted Vec per relation of the wiki page */ }
    pub fn read(bytes: &[u8]) -> Result<UnitFacts, FactError> { todo!() }

    pub struct Rule { pub id: RuleId, pub query: Query, pub message: Template,
                      pub correction: Template, pub planted: &'static str, pub control: &'static str }
}

/// 02:33-36.
pub mod page02 {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Kinds(u16);
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Edge { pub from: u32, pub to: u32 }
    pub fn propagate(own: &[Kinds], edges: &[Edge]) -> Vec<Kinds> { todo!() }
    pub fn over_budget(eff: Kinds, budget: Kinds) -> Kinds { todo!() }
}

/// 03:28-49, 03:55-56.
pub mod page03 {
    use crate::named_only::*;

    pub mod cap {
        use std::io;
        // Shown as unit structs, which any module can write as a value. Kept as shown.
        pub struct ReadDir; pub struct WriteDir; pub struct Subprocess; pub struct Clock; pub struct Entropy; pub struct Environment;
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum Ambient { Arg(usize), Env(&'static str), Fixed(&'static str) }
        impl WriteDir { pub fn open_ambient(from: Ambient) -> io::Result<WriteDir> { todo!() } }

        pub mod fs {
            use crate::named_only::*;
            #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
            pub enum Request { Read { dir: Slot, name: EntryName }, List { dir: Slot },
                               Write { dir: Slot, name: EntryName, bytes: Bytes }, SyncData { dir: Slot, name: EntryName },
                               Rename { dir: Slot, from: EntryName, to: EntryName }, Remove { dir: Slot, name: EntryName },
                               SyncEntries { dir: Slot } }
            #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
            pub enum Answer { Done, Bytes(Bytes), Names(Names), Failed(FsError) }
        }
        pub mod publish {
            use crate::named_only::*;
            #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
            pub struct Publish { pub dir: Slot, pub name: EntryName, pub bytes: Bytes }
        }

        /// 05:65 "`cap::Request` and `cap::Answer` are the sums of the vocabularies of the library's capabilities."
        /// No page shows either enum. Two vocabularies are shown, `fs` and `publish`, so the sum has two members.
        /// `Subprocess`, `Clock`, `Entropy` and `Environment` (03:34) have no vocabulary on any page.
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum Request { Fs(fs::Request), Publish(publish::Publish) }
        /// `publish` shows no answer type, so the sum has one member.
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum Answer { Fs(fs::Answer) }

        /// w03:80 "`ReadDir::open_ambient(source)` and the like", against 03:36 "the only way to get one" on
        /// `WriteDir` alone. The other four capabilities have no minting function on any page.
        impl ReadDir { pub fn open_ambient_wiki03(from: Ambient) -> io::Result<ReadDir> { todo!() } }
    }

    pub mod brand {
        use core::marker::PhantomData;
        pub struct Brand<'b>(PhantomData<fn(&'b ()) -> &'b ()>);
        pub struct Id<'b>(usize, PhantomData<fn(&'b ()) -> &'b ()>);
        pub struct BrandedVec<'b, X>(Vec<X>, Brand<'b>);
        // `push` counts before the change: after it, a subtraction could stop with the vector half done.
        pub fn with_brand<R>(f: impl for<'b> FnOnce(Brand<'b>) -> R) -> R { f(Brand(PhantomData)) }
        impl<'b, X> BrandedVec<'b, X> {
            pub fn new(brand: Brand<'b>) -> Self { Self(Vec::new(), brand) }
            pub fn push(&mut self, x: X) -> Id<'b> { let id = Id(self.0.len(), PhantomData); self.0.push(x); id }
        }
    }

    pub mod pool {
        use core::marker::PhantomData;
        pub struct Issuer;
        pub struct Pool<X>(Vec<X>);
        pub struct Handle<X>(u64, PhantomData<X>);
        impl<X> Pool<X> {
            pub fn new(issuer: &mut Issuer) -> Self { todo!() }
            pub fn insert(&mut self, x: X) -> Handle<X> { todo!() }
            pub fn get(&self, h: &Handle<X>) -> Option<&X> { todo!() }
        }
    }

    pub struct ConstructDef { pub marker_trait: DefPath, pub intro: &'static [Origin], pub ops: &'static [Origin], pub frozen: bool }
}

/// 04:46-51.
pub mod page04 {
    use crate::{named_only::*, page01::Header, page06::{ClaimId, Evidence}};
    pub trait Engine {
        fn digest(&self) -> Digest;
        fn can_check(&self, claim: &ClaimInput) -> bool;
        fn check(&self, claim: &ClaimInput, bounds: &Bounds, out: &RecordDir) -> Result<(), EngineError>;
    }
    // The same text as 06:34.
    pub struct Record { pub claim: ClaimId, pub evidence: Evidence, pub engine: Digest, pub header: Header }
}

/// 05:39-63, 05:70-79.
pub mod page05 {
    use crate::{named_only::*, page03::cap};
    use std::process::ExitCode;

    /// 05:40 "`Data`: kernel shape, checked by rule". No page shows the trait or says which operations it gives
    /// (`Clone`? `Eq`? `Hash`?), so it has no method and no supertrait, and everything implements it.
    pub trait Data {}
    impl<T: ?Sized> Data for T {}

    pub trait Kernel {
        type State: Data; type Command: Data; type Event: Data;
        fn init() -> Self::State;
        fn step(state: &Self::State, input: Input<Self>) -> (Self::State, Action);
    }
    pub enum Input<K: Kernel + ?Sized> { Start(K::Command), Answer(cap::Answer), Event(K::Event) }
    pub enum Action { Do(cap::Request), Wait, Exit(ExitCode) }
    /// w00:26, w00:86: `exit` carries nothing there; 05:45 gives it an `ExitCode`.
    pub enum Action_wiki00 { Do(cap::Request), Wait, Exit }

    /// Known from the one call at 05:50 only. The array's element type is fixed by that call, so a table can hold
    /// capabilities of one type.
    pub struct Caps(());
    impl Caps { pub fn new<const N: usize>(table: [(Slot, std::io::Result<cap::WriteDir>); N]) -> Caps { todo!() } }
    /// Known from 05:51. "the only caller of `step`; reads the command; interprets requests".
    pub fn run<K: Kernel>(caps: Caps) -> ExitCode { todo!() }

    /// w00:75 `c = (s, w, p, q)`; 05:56 shows the name `Config<Store>` and no field.
    pub struct Config<K: Kernel> { pub state: K::State, pub world: World, pub pending: Pend, pub queue: Vec<Input<K>> }
    /// w00:76.
    pub enum Pend { Off, Idle, Busy(cap::Request) }

    pub trait Capability {
        type Request: Data; type Answer: Data; type Model: Data;
        fn perform(&self, request: Self::Request) -> Self::Answer;
        fn sem(model: &Self::Model, request: &Self::Request) -> NonEmpty<(Self::Model, Self::Answer)>;
        fn power(model: &Self::Model) -> NonEmpty<Self::Model>;
        fn others(model: &Self::Model) -> Vec<Self::Model>;
        fn read(host: &Sandbox) -> Self::Model;
        fn write(host: &Sandbox, model: &Self::Model);
        const LEAVES_OUT: &'static [&'static str];
    }
    /// w00:62: `others : W -> P(W x (Ext + epsilon))`. 05:75 drops the event, so no capability can say that one
    /// arrives.
    pub trait Others_wiki00 { type Model; type Event; fn others(model: &Self::Model) -> Vec<(Self::Model, Option<Self::Event>)>; }
}

/// 06:31-37.
pub mod page06 {
    use crate::{named_only::*, page01::Header};
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct ClaimId { pub kind: ClaimKind, pub subject: SubjectKey, pub statement: Hash256 }
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum Evidence { Refuted(Witness), Unchecked, Stated, Held { cover: Coverage, assumes: AssumptionSet } }
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Obligation { pub claim: ClaimId, pub minimum: Evidence }
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct Record { pub claim: ClaimId, pub evidence: Evidence, pub engine: Digest, pub header: Header }
    pub enum Verdict { Green(Green), Red(Vec<Reason>) }
    /// "`Green` has a private constructor".
    pub struct Green(());
    pub fn verdict(policy: &Policy, owed: &[Obligation], records: &[Record], errors: &[RunError]) -> Verdict { todo!() }
    pub fn at_least(policy: &Policy, minimum: &Evidence, shown: &Evidence) -> bool { todo!() }
}

/// 07:34-38.
pub mod page07 {
    use crate::named_only::*;
    use std::collections::BTreeMap;
    pub struct Manifest { pub entries: BTreeMap<EntryKey, Entry> }
    pub enum Mark { Same, Tighter, Looser, Incomparable }
    pub struct Change { pub key: EntryKey, pub base: Option<Entry>, pub candidate: Option<Entry>, pub mark: Mark }
    pub fn compare(base: &Manifest, candidate: &Manifest) -> Vec<Change> { todo!() }
    pub fn count(changes: &[Change]) -> u32 { todo!() }
}

/// 08:37-39.
pub mod page08 {
    use crate::named_only::*;
    pub trait Generator { fn id(&self) -> &'static str; fn generate(&self, tree: &TreeView) -> Vec<u8>; }
    pub trait Tie { fn id(&self) -> &'static str; fn holds(&self, tree: &TreeView) -> bool;
                    fn part(&self, tree: &TreeView, how: &Parting) -> TreeView; }
}

/// 09:16-18.
pub mod page09 {
    pub struct Assumption { pub id: &'static str, pub text: &'static str, pub if_false: &'static str,
                            pub guard: Option<&'static str> }
    pub const TRUSTED_BASE: &[Assumption] = &[ /* T1 … T22 */ ];
}

/// w00:149-151, and the types of `crates/tauten-pool-kernel` that it speaks about.
pub mod wiki00 {
    pub use crate::named_only::{AllocAction, RawHandle, SlotMeta, SlotState};
    pub fn is_live(slots: &[SlotMeta], handle: RawHandle) -> bool { todo!() }
    pub fn alloc_slot(slots: &mut Vec<SlotMeta>) -> AllocAction { todo!() }
    pub fn free_slot(slots: &mut [SlotMeta], handle: RawHandle) -> bool { todo!() }
}

pub use named_only::{Refused, Slot};
pub use page03::{brand, cap, pool};
pub use page05::{Action, Capability, Caps, Config, Data, Input, Kernel, Pend, run};

/// What a snippet is compiled under: one glob, so that a snippet's own definitions win over it.
pub mod prelude {
    pub use crate::named_only::*;
    pub use crate::{page01::*, page02::*, page03::*, page05::*, page07::*, page08::*, page09::*, wiki00::*};
    pub use crate::page04::Engine;
    pub use crate::page06::{ClaimId, Evidence, Green, Obligation, Record, Verdict, at_least, verdict};
    pub use crate::cap::Ambient;
    pub use std::{collections::BTreeMap, io, path::Path, process::ExitCode};
}
