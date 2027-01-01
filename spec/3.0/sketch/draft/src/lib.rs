//! A small product from its first decision to its built program: a draft is published when it is approved and not
//! blocked, and a published page is never half a page.
//!
//! * [`policy`]: the decision, its law and its cases.
//! * [`kernel`]: the start of the program, the order of its effects, and what it claims about them.
//! * `walkthrough.rs` prints each step of a change to this product, with what a run showed or the stop that is there.
pub mod kernel;
pub mod policy;
