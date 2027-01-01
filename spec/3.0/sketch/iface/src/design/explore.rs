//! tauten's one explorer, for any product, and the two things an invariant is written over.
use super::program::{begin, perform};
use super::{Action, Data, Exit, Explorer, Input, Invocation, Issuer, Kernel, RawEvent, Request, Status, Wait, World, program};
use std::collections::{HashSet, VecDeque};

/// A configuration: the kernel's state, the world it runs in, the process, and the inputs that wait.
pub struct Config<'a, K: Kernel, W> { pub state: &'a K::State, pub world: &'a W, pub pending: Pending<'a>, pub queue: &'a [Input<K::Command, K::Event>] }
#[derive(Debug, PartialEq, Eq)]
pub enum Pending<'a> { Off, Idle, Busy(&'a Request) }

/// What a claim remembers of the run and no configuration holds, such as "the last value that was acknowledged". The
/// claim states how it grows; the harness keeps it, it survives a crash, and no kernel can read it.
///
/// It grows with each step of the kernel, and with nothing else: from what the kernel was given and the action that it
/// answered with. The answer to a request is what the kernel is given next. So an end of the run is seen too, with its
/// status. `Model.Fold` in `lean/Spec3/P00Model.lean`.
pub trait History<K: Kernel>: Data {
    fn begin() -> Self;
    fn told(self, input: &Input<K::Command, K::Event>, action: &Action<K::Pass>) -> Self;
}

/// One run to its end, as `drive`, with every configuration it passes and what the claim remembers there.
pub fn follow<K: Kernel, W: World, H: History<K>>(inv: &Invocation, world: &mut W, mut see: impl FnMut(Config<K, W>, &H)) -> Result<Status, Rest> {
    let (input, run, owes) = match begin::<K>(inv, world) { Ok(begun) => begun, Err(status) => return Ok(status) };
    let by = Explorer(());
    let (mut state, mut queue, mut h) = (K::init(&mut Issuer::of_the_loop()), vec![input], H::begin());
    loop {
        see(Config { state: &state, world, pending: Pending::Idle, queue: &queue }, &h);
        let Some(input) = queue.pop() else { return Err(Rest::Broken) };
        let given = input.copy(&by);
        let (next, action) = K::step(state, input);
        state = next;
        h = h.told(&given, &action);
        match action {
            Action::Do(request) => {
                see(Config { state: &state, world, pending: Pending::Busy(&request), queue: &queue }, &h);
                queue.push(Input::Answer(perform(world, request)));
            }
            Action::Wait(wait) => while queue.is_empty() {
                let Some(raw) = world.next(&wait) else { return Err(Rest::Waiting(wait)) };
                queue.extend(K::decode(raw).map(Input::Event));
            },
            Action::Exit(exit) => {
                see(Config { state: &state, world, pending: Pending::Off, queue: &[] }, &h);
                return match end(owes, run, &exit) { Rest::Off(status) => Ok(status), broken => Err(broken) };
            }
        }
    }
}

/// Where a run comes to rest when nobody else moves.
#[derive(Debug, PartialEq, Eq)]
pub enum Rest { Off(Status), Waiting(Wait), TooLong, Broken }

/// Runs one input to where the kernel rests, within so many of its own steps.
pub fn quiet<K: Kernel, W: World>(owes: program::Owes, run: program::RunId, mut state: K::State, mut input: Input<K::Command, K::Event>, world: &mut W, within: usize) -> (K::State, Rest) {
    for _ in 0..within {
        let (next, action) = K::step(state, input);
        state = next;
        input = match action {
            Action::Do(request) => Input::Answer(perform(world, request)),
            Action::Wait(wait) => return (state, Rest::Waiting(wait)),
            Action::Exit(exit) => return (state, end(owes, run, &exit)),
        };
    }
    (state, Rest::TooLong)
}
fn end<P: program::Pass>(owes: program::Owes, run: program::RunId, exit: &Exit<P>) -> Rest {
    program::settle(owes, run, exit).map_or(Rest::Broken, Rest::Off)
}

/// One quiet run: from where, with which event (`None` for the start of the program), to where.
pub struct Seen<'a, K: Kernel, W> { pub before: &'a K::State, pub event: Option<&'a RawEvent>, pub after: &'a K::State, pub world: &'a W, pub rest: &'a Rest }

/// Every state the kernel can rest in after at most `depth` of these events, each quiet run followed to its end. Two
/// rests with one state are one, whatever the world holds. Returns how many there are, or the status of a program that
/// ended before its first step.
pub fn explore<K: Kernel, W: World + Clone>(inv: &Invocation, world: &W, events: &[RawEvent], within: usize, depth: usize, mut see: impl FnMut(Seen<K, W>)) -> Result<usize, Status> {
    let by = Explorer(());
    let mut first = world.clone();
    let (input, run, owes) = begin::<K>(inv, &mut first)?;
    let init = K::init(&mut Issuer::of_the_loop());
    let (state, rest) = quiet::<K, W>(owes, run, init.copy(&by), input, &mut first, within);
    see(Seen { before: &init, event: None, after: &state, world: &first, rest: &rest });
    let (mut seen, mut queue) = (HashSet::from([state.copy(&by)]), VecDeque::new());
    if let Rest::Waiting(wait) = rest { queue.push_back((state, first, wait, 0)); }
    while let Some((state, world, wait, at)) = queue.pop_front() {
        if at == depth { continue }
        for raw in events.iter().filter(|e| wait.takes(e)) {
            let Some(event) = K::decode(raw.copy(&by)) else { continue };
            let mut then = world.clone();
            let (after, rest) = quiet::<K, W>(owes, run, state.copy(&by), Input::Event(event), &mut then, within);
            see(Seen { before: &state, event: Some(raw), after: &after, world: &then, rest: &rest });
            if let Rest::Waiting(wait) = rest && seen.insert(after.copy(&by)) { queue.push_back((after, then, wait, at + 1)); }
        }
    }
    Ok(seen.len())
}
