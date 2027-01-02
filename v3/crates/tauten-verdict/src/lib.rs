//! The judge of tauten 3.0. One pure function, [`verdict`](verdict::verdict), says green or red, and names each reason for red.
//!
//! `v3/stage0` translates this crate to Lean and shows that the function is `Spec3.Judge.judge` of
//! `spec/3.0/lean/Spec3/P06Interface.lean`, for all inputs that meet four conditions. An equality under a condition that nobody
//! meets says nothing of the program that runs, so here is who meets each:
//!
//! | The theorem assumes | True of every value that a caller can build, because | Why Lean has it as a condition |
//! |---|---|---|
//! | each set in a record rises strictly | [`Hashes`](hashes::Hashes) has a private field, and [`checked`](hashes::Hashes::checked) alone makes one. Shown: it lets through exactly the lists that rise (`checked_is_sorted`) | the translation has no privacy: a `Hashes` there is any list |
//! | each obligation asks for something | [`Need`](verdict::Minimum::Need) holds an [`Asked`](coverage::Asked), whose field is private, and [`checked`](coverage::Asked::checked) alone makes one. Shown: it refuses exactly the empty coverages (`asked_is_not_empty`) | the same: an `Asked` there is any coverage |
//! | each record covers something | [`ValidRecord`](verdict::ValidRecord) has private fields, and [`validate`](verdict::validate) alone makes one. Shown: what it lets through covers something (`validate_lets_through`) | the same |
//! | the lengths of the four lists and one more fit `usize` | a slice takes at most `isize::MAX` bytes, and no member of these lists is smaller than 16 bytes (the test `no_list_is_too_long`; each holds a hash). Shown: then the lengths fit (`lengths_fit`) | the translation has no sizes in memory |
//!
//! `verdict_of_built_values` joins them: its conditions are that each value came from its constructor, and the sizes above.
//!
//! **What no type makes true**, and the caller owes: that a [`RunId`](run::RunId) was drawn for one run and no other; that one
//! [`Hash256`](hashes::Hash256) stands for one text; and that the plan, the obligations and the errors are those of the run.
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
//! | coverage | [`Coverage`](coverage::Coverage) |
//! | evidence | [`Evidence`](verdict::Evidence) |
//! | minimum | [`Minimum`](verdict::Minimum) |
//! | meets | [`meets`](verdict::meets) |
//! | job | [`Job`](verdict::Job) |
//! | plan | [`Plan`](verdict::Plan): the type. What computes it, from the policy and the ledger, is in `cargo-tauten` |
//! | record | [`Record`](verdict::Record), [`Grant`](verdict::Grant), [`Found`](verdict::Found) |
//! | valid | [`validate`](verdict::validate) |
//! | green, judge | [`verdict`](verdict::verdict) |
//! | unchecked | [`unchecked`](verdict::unchecked) |
//! | strength, label, failures | not here yet: they serve the policy, the printed result and the ledger |
#![forbid(unsafe_code)]
pub mod coverage;
pub mod hashes;
pub mod run;
pub mod verdict;
