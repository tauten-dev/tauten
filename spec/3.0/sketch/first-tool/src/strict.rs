//! The run plan against the pages' interfaces alone. It reaches the policy file and the result file, and nothing
//! between them: every step that makes it tauten needs something that no page has.
use crate::{types::{Raw, read_policy}, verdict::{Verdict, verdict}};
use std::process::ExitCode;
use tauten::cap::{self, fs::{Answer, Request}, publish::Publish};
use tauten::named_only::{Bytes, EntryName};
use tauten::{Action, Input, Kernel, Slot};

pub enum State { Ready, Policy, Result(Option<ExitCode>) }
pub struct CargoTauten;
impl Kernel for CargoTauten {
    type State = State;
    /// STOP B-03: nothing makes one of these from `cargo tauten test`.
    type Command = ();
    type Event = ();
    fn init() -> State { State::Ready }
    fn step(s: &State, input: Input<Self>) -> (State, Action) {
        let name = |n: &str| EntryName::try_new(n.into()).ok();
        let gone = || (State::Ready, Action::Exit(ExitCode::FAILURE));
        match (s, input) {
            // STOP T-04: `Slot::Store` is a directory somebody names in an argument; the workspace is found, not named.
            (State::Ready, Input::Start(())) => match name("tauten.toml") {
                Some(name) => (State::Policy, Action::Do(cap::Request::Fs(Request::Read { dir: Slot::Store, name }))),
                None => gone(),
            },
            (State::Policy, Input::Answer(cap::Answer::Fs(Answer::Bytes(b)))) => {
                let Some(policy) = read_policy(&Raw(b.0)) else { return gone() };
                // STOP T-03, no nonce. STOP T-01, no directory for the run. STOP B-06, B-07, no hash of the tree.
                // STOP T-02, no reader and no engine can be started. So nothing is owed, nothing is shown, and the
                // verdict is the only one this kernel can ever reach:
                let (word, code) = match verdict(&policy, &[], &[], &[]) { Verdict::Green(_) => ("green", ExitCode::SUCCESS), Verdict::Red(_) => ("red", ExitCode::FAILURE) };
                let Some(name) = name("result.json") else { return gone() };
                let publish = Publish { dir: Slot::Store, name, bytes: Bytes(word.into()) };
                (State::Result(Some(code)), Action::Do(cap::Request::Publish(publish)))
            }
            // STOP B-02: the result cannot be printed.
            (State::Result(code), Input::Answer(_)) => (State::Result(None), Action::Exit(code.unwrap_or(ExitCode::FAILURE))),
            _ => gone(),
        }
    }
}
