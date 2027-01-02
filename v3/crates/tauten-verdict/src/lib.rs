//! The judge of tauten 3.0. One function decides, [`verdict`](verdict::verdict()): it says green or red, and names each reason for red.
//!
//! **What holds of it.** For every plan, list of obligations, list of found records and list of errors that code outside this crate can
//! build, the verdict is that of `Spec3.Judge.Run.judge` (`spec/3.0/lean/Spec3/P06Interface.lean`) on the same inputs, or red with a
//! reason where an input breaks a condition that the definition assumes. A green names the run and the tree of that plan. Nothing that
//! lasts beyond the run can be made except from that green. `v3/stage0` translates this crate to Lean and shows it: `Everything` in
//! `v3/stage0/proof/Statement.lean` is the statement, and it has no condition but that the values came from their constructors.
//!
//! ```
//! # use tauten_verdict::verdict::*;
//! # fn refuse(_: Invalid) {}
//! # fn keep(_: &Green) {}
//! fn end(plan: &Plan, owed: &[Obligation], found: &[Found], errors: &[RunError]) -> bool {
//!     // For the reader: which records are left out, and why. The verdict asks again.
//!     found.iter().filter_map(|f| validate(plan, f).err()).for_each(refuse);
//!     match verdict(plan, owed, found, errors) {
//!         Verdict::Green(green) => { keep(&green); true }
//!         Verdict::Red(_) => false,
//!     }
//! }
//! ```
//!
//! | The definition assumes | So here |
//! |---|---|
//! | the key and the grant are functions of the job | [`Plan::checked`](verdict::Plan::checked) refuses a plan with two entries for one job, and nobody changes a plan after that |
//! | a coverage has a point | [`Coverage::checked`](coverage::Coverage::checked) refuses the others |
//! | a set is its members | [`Hashes::checked`](hashes::Hashes::checked) takes a list that rises strictly, and no other: one set, one value |
//! | a record is valid for the run at hand | [`verdict`](verdict::verdict()) asks [`validate`](verdict::validate), with its own plan, and leaves the others out. There is no value that says "was valid" |
//! | each job is about a claim that is owed: without that, the definition takes no notice of a counterexample | the verdict is red with [`NotOwed`](verdict::Reason::NotOwed) |
//! | lists have any length | a slice takes at most `isize::MAX` bytes, and no member here is smaller than 16 bytes (the test `no_list_is_too_long`), so the reasons fit in a `Vec` |
//!
//! The first three are private fields, which the translation does not have: there a value "came from its constructor" is a condition
//! (`Made...`). So this is what the compiler holds, and Lean does not:
//!
//! ```compile_fail,E0616
//! fn change(plan: &mut tauten_verdict::verdict::Plan) { plan.cache = true; }
//! ```
//! ```compile_fail,E0451
//! # use tauten_verdict::{hashes::Hash256, run::RunId, verdict::Green};
//! fn forge(run: RunId, tree: Hash256) -> Green { Green { run, tree, lasting: vec![] } }
//! ```
//! ```compile_fail,E0451
//! # use tauten_verdict::verdict::{ClaimId, Evidence, Lasting};
//! fn forge(claim: ClaimId, evidence: Evidence) -> Lasting { Lasting { claim, evidence } }
//! ```
//! ```compile_fail,E0599
//! # use tauten_verdict::verdict::{Green, Lasting};
//! fn take(green: &Green) -> Lasting { green.lasting()[0].clone() }
//! ```
//!
//! **What is left to the world**, and no code here can see: that a [`RunId`](run::RunId) was drawn for one run and no other; that one
//! [`Hash256`](hashes::Hash256) stands for one text; and that the plan, the obligations, the records and the errors are those of the run:
//! that the tree of the header is the tree that was read, and that no record or error was left out.
//!
//! **The form.** The translator reads loops, and a search only in a function of its own. So there are no iterator adapters, no
//! sets of the library and no texts here: a text is its hash ([`Name`](hashes::Name)). The types have no `Debug` and no `Hash`,
//! because those come out of the translation without a meaning, and a kernel does not format. What is written and read is in
//! `tauten-records`.
//!
//! **Against page 6** of the design (`spec/3.0/status/P06.tsv`), each row that is `defined`:
//!
//! | Row | Here |
//! |---|---|
//! | coverage | [`Coverage`](coverage::Coverage), of some [`Points`](coverage::Points) |
//! | evidence | [`Evidence`](verdict::Evidence) |
//! | minimum | [`Minimum`](verdict::Minimum) |
//! | meets | [`meets`](verdict::meets) |
//! | job | [`Job`](verdict::Job) |
//! | plan | [`Plan`](verdict::Plan): the type. What computes it, from the policy and the ledger, is in `cargo-tauten` |
//! | record | [`Record`](verdict::Record), [`Grant`](verdict::Grant), [`Found`](verdict::Found) |
//! | valid | [`validate`](verdict::validate) |
//! | green, judge | [`verdict`](verdict::verdict()) |
//! | unchecked | [`unchecked`](verdict::unchecked) |
//! | lasting (page 7) | [`Lasting`](verdict::Lasting) |
//! | strength, label, failures | not here yet: they serve the policy, the printed result and the ledger |
#![forbid(unsafe_code)]
pub mod coverage;
pub mod hashes;
pub mod run;
pub mod verdict;
