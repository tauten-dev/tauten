//! A program from its first argument to its status.
use super::{opening, publication, verdict::Green};
use super::{Answer, Data, Error, Issuer, Never, RawEvent, Request, Slot, Stream, Wait};
use std::collections::BTreeMap;
use std::num::NonZeroU8;
use std::process::ExitCode;

/// A product. Every function here is pure; `main` is `tauten::main!(TheKernel);`.
pub trait Kernel: Sized + 'static {
    type State: Data;
    type Command: Data;
    /// [`Never`] in a program that does not wait.
    type Event: Data;
    /// What ends a check with status 0. [`Never`] in a program without one.
    type Pass: Pass;

    /// Everything this program can ever open. A plan selects from it and cannot add to it.
    const ROOTS: &'static [Root];
    /// The environment variables `start` may read.
    const VARIABLES: &'static [&'static str] = &[];

    fn start(inv: &Invocation) -> Start<Self::Command>;
    /// What a run of this command owes before it may end with 0. Whatever `start` can return is a `Command`, and there is
    /// no default, so a command that nobody thought of is an error of the compiler or a finding of the reader.
    fn owes(command: &Self::Command) -> Owes;
    fn decode(raw: RawEvent) -> Option<Self::Event>;
    /// The issuer is the loop's. It is how a product comes to a pool.
    fn init(issuer: &mut Issuer) -> Self::State;
    /// The state moves in and out, so nothing in it is copied.
    fn step(state: Self::State, input: Input<Self::Command, Self::Event>) -> (Self::State, Action<Self::Pass>);
}

/// The arguments after the program's name, and those of `Kernel::VARIABLES` that are set.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Invocation { pub args: Vec<String>, pub vars: BTreeMap<&'static str, String> }

#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Start<C> { Run { command: C, plan: Plan }, End(End) }
/// An end before anything was opened.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum End {
    /// Help, a version: to standard output, status 0. Refused when the arguments do not ask for one of the two.
    Told(String),
    /// Arguments that say nothing: to standard error, status 2.
    Usage(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Owes {
    /// The command says that something holds or was done: status 0 takes a [`Pass`] of its run.
    APass,
    /// Status 0 says only that the program came to its end. It is a relaxation, so it has a reason and is counted.
    Nothing { because: &'static str },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Root { Dir { slot: Slot, from: From, rights: Rights }, Program { slot: Slot, name: &'static str }, Terminal }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum From {
    /// The directory that an argument names.
    Argument,
    /// The directory that holds the file an argument names.
    BesideArgument,
    Variable(&'static str),
    Fixed(&'static str),
    /// The nearest directory, from the working one upwards, that has this entry.
    Above { marker: &'static str },
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Rights { Read, Write }
impl Root {
    pub const fn slot(&self) -> Slot {
        match self { Root::Dir { slot, .. } | Root::Program { slot, .. } => *slot, Root::Terminal => Slot("terminal") }
    }
}

/// What to open, in this order.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default, Data)]
pub struct Plan(pub Vec<Open>);
/// A place in `Kernel::ROOTS`, and the argument that fills it if it takes one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub struct Open { pub root: usize, pub argument: Option<usize> }
impl Open {
    pub const fn root(root: usize) -> Open { Open { root, argument: None } }
    pub const fn argument(root: usize, argument: usize) -> Open { Open { root, argument: Some(argument) } }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Input<C, E> {
    Start { command: C, run: RunId },
    /// In place of `Start`: this root could not be opened, and the ones after it in the plan were not tried.
    Unopened { slot: Slot, error: Error },
    Answer(Answer),
    Event(E),
}
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub enum Action<P> { Do(Request), Wait(Wait), Exit(Exit<P>) }

/// Names one run. The loop draws it; nothing else can make one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub struct RunId([u8; 16]);
impl RunId {
    pub fn bytes(&self) -> [u8; 16] { self.0 }
    #[cfg(test)]
    pub(super) fn numbered(n: u8) -> RunId { RunId([n; 16]) }
}

/// Proof that what was asked for holds, made in one run and good for that run alone. A product's own type of pass has a
/// private field and one function that makes it, which is a decision and owes its law.
pub trait Pass: Data { fn run(&self) -> RunId; }
impl Pass for Never { fn run(&self) -> RunId { match *self {} } }
impl Pass for Green { fn run(&self) -> RunId { self.of() } }

/// How a run ends.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub enum Exit<P> {
    /// Status 0 of a command that owes nothing.
    Done,
    /// Status 0 of a command that owes a pass.
    Passed(P),
    Failed(Failure),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub struct Failure(NonZeroU8);
impl Failure {
    /// What was asked about does not hold.
    pub const NO: Failure = Failure(NonZeroU8::new(1).unwrap());
    /// It could not be found out, or the arguments say nothing.
    pub const ERROR: Failure = Failure(NonZeroU8::new(2).unwrap());
    /// The product broke a rule of the loop.
    const BROKEN: Failure = Failure(NonZeroU8::new(70).unwrap());
    pub const fn code(code: NonZeroU8) -> Failure { Failure(code) }
}

/// The number a run ended with. It can be compared with the one a real process left, and no product can make one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub struct Status(u8);
impl Status { pub fn number(self) -> u8 { self.0 } }

/// Decided here, from the words themselves and not by the product's `start`.
pub fn asks_to_be_told(inv: &Invocation) -> bool { inv.args.iter().any(|a| ["--help", "-h", "help", "--version", "-V", "version"].contains(&a.as_str())) }
/// The one place where a status is made. `None`: the product ended with 0 a command that owes a pass, and has none for
/// this run.
pub fn settle<P: Pass>(owes: Owes, run: RunId, exit: &Exit<P>) -> Option<Status> {
    match exit {
        Exit::Failed(Failure(code)) => Some(Status(code.get())),
        Exit::Passed(pass) if pass.run() == run => Some(Status(0)),
        Exit::Done if owes != Owes::APass => Some(Status(0)),
        Exit::Passed(_) | Exit::Done => None,
    }
}

/// The real side of every request, or a model of it.
pub trait World {
    /// Never a composite request: those come as the steps of `publish`.
    fn ask(&mut self, request: &Request) -> Answer;
    fn publish(&mut self, step: &publication::Step) -> Result<(), Error>;
    fn open(&mut self, step: &opening::Step) -> opening::Got;
    /// The next event that the wait takes. `None`: none will ever come.
    fn next(&mut self, wait: &Wait) -> Option<RawEvent>;
}

/// One request of a kernel, to its answer.
pub fn perform(world: &mut impl World, request: Request) -> Answer {
    let (mut job, mut step) = match publication::start(request) {
        Ok(started) => started,
        Err(single) => return world.ask(&single),
    };
    loop {
        match job.answer(world.publish(&step)) {
            publication::Next::Do(next, then) => (job, step) = (next, then),
            publication::Next::End(answer) => return answer,
        }
    }
}

pub(super) fn say(world: &mut impl World, to: Stream, text: String) -> Answer { world.ask(&Request::Print { to, text }) }
fn broken(world: &mut impl World, what: &str) -> Status {
    say(world, Stream::Err, format!("tauten: the program broke a rule: {what}\n"));
    Status(Failure::BROKEN.0.get())
}

type Begun<K> = (Input<<K as Kernel>::Command, <K as Kernel>::Event>, RunId, Owes);
/// Up to the first input of `step`, or to the end of a program that needs none.
pub(super) fn begin<K: Kernel>(inv: &Invocation, world: &mut impl World) -> Result<Begun<K>, Status> {
    let (command, plan) = match K::start(inv) {
        Start::Run { command, plan } => (command, plan),
        Start::End(End::Usage(text)) => { say(world, Stream::Err, text); return Err(Status(Failure::ERROR.0.get())) }
        Start::End(End::Told(text)) => {
            if !asks_to_be_told(inv) { return Err(broken(world, "`start` ended with success a run that did not ask for help")) }
            let told = say(world, Stream::Out, text);
            return Err(Status(if told == Answer::Done { 0 } else { Failure::ERROR.0.get() }));
        }
    };
    let Answer::Random(bytes) = world.ask(&Request::Random) else {
        say(world, Stream::Err, "tauten: the system gives no random bytes\n".into());
        return Err(Status(Failure::ERROR.0.get()));
    };
    let (run, owes) = (RunId(bytes), K::owes(&command));
    let mut next = match opening::start(K::ROOTS, &plan, inv) {
        Ok(next) => next,
        Err(why) => return Err(broken(world, &format!("the plan does not fit its roots, {why:?}"))),
    };
    loop {
        next = match next {
            opening::Next::Do(opening, step) => opening.answer(world.open(&step)),
            opening::Next::Opened => return Ok((Input::Start { command, run }, run, owes)),
            opening::Next::Unopened { slot, error } => return Ok((Input::Unopened { slot, error }, run, owes)),
        }
    }
}

/// The loop, in any world: `run` gives it the real one, a test a model.
pub fn drive<K: Kernel>(inv: &Invocation, world: &mut impl World) -> Status {
    let (mut input, run, owes) = match begin::<K>(inv, world) { Ok(begun) => begun, Err(status) => return status };
    let mut state = K::init(&mut Issuer::of_the_loop());
    loop {
        let (next, action) = K::step(state, input);
        state = next;
        input = match action {
            Action::Do(request) => Input::Answer(perform(world, request)),
            Action::Wait(wait) => loop {
                match world.next(&wait) {
                    Some(raw) => if let Some(event) = K::decode(raw) { break Input::Event(event) },
                    None => return broken(world, "it waits for what can never come"),
                }
            },
            Action::Exit(exit) => return settle(owes, run, &exit).unwrap_or_else(|| broken(world, "a command that owes a pass ended with success and without one of this run")),
        };
    }
}

/// The only way from a product to the real world.
pub fn run<K: Kernel>() -> ExitCode {
    let mut host = super::host::Host::default();
    let inv = std::env::args_os().skip(1).map(|a| a.into_string()).collect::<Result<Vec<_>, _>>();
    let Ok(args) = inv else {
        say(&mut host, Stream::Err, "an argument is not text\n".into());
        return ExitCode::from(Failure::ERROR.0.get());
    };
    let vars = K::VARIABLES.iter().filter_map(|name| Some((*name, std::env::var(name).ok()?))).collect();
    ExitCode::from(drive::<K>(&Invocation { args, vars }, &mut host).number())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[derive(Debug, PartialEq, Eq, Hash, Data)]
    struct Mine(RunId);
    impl Pass for Mine { fn run(&self) -> RunId { self.0 } }

    #[test]
    fn what_owes_a_pass_ends_with_0_only_through_one_of_its_own_run() {
        let (run, other) = (RunId([1; 16]), RunId([2; 16]));
        let end = |owes, exit| settle::<Mine>(owes, run, &exit).map(Status::number);
        assert_eq!(end(Owes::APass, Exit::Passed(Mine(run))), Some(0));
        assert_eq!(end(Owes::APass, Exit::Passed(Mine(other))), None);
        assert_eq!(end(Owes::APass, Exit::Done), None);
        assert_eq!(end(Owes::Nothing { because: "it prints" }, Exit::Done), Some(0));
        assert_eq!(end(Owes::APass, Exit::Failed(Failure::NO)), Some(1));
    }
    #[test]
    fn a_run_is_told_only_what_it_asked_to_be_told() {
        let inv = |words: &str| Invocation { args: words.split(' ').map(str::to_owned).collect(), ..Invocation::default() };
        for told in ["--help", "check --help", "--version", "help"] { assert!(asks_to_be_told(&inv(told)), "{told}"); }
        for other in ["--repo d check", "list", ""] { assert!(!asks_to_be_told(&inv(other)), "{other}"); }
    }
}
