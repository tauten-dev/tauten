//! The start of the program, the order of its effects, and what is claimed of them.
use crate::policy::{Draft, may_publish, parse};
use tauten::{design::*, text};

pub const SITE: Slot = Slot("site");
pub const HELP: &str = "usage: draft [--in DIR] publish NAME\n  publishes DIR/drafts/NAME as DIR/public/NAME\n";

#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Publication { pub draft: RelPath, pub page: RelPath }

pub fn start(inv: &Invocation) -> Start<Publication> {
    let usage = |why: &str| Start::End(End::Usage(format!("{why}\n{HELP}")));
    let words: Vec<&str> = inv.args.iter().map(String::as_str).collect();
    let (root, name) = match words[..] {
        ["--help"] => return Start::End(End::Told(HELP.into())),
        ["publish", name] => (Open::root(0), name),
        ["--in", _, "publish", name] => (Open::argument(1, 1), name),
        _ => return usage("say which draft to publish"),
    };
    let below = |dir: RelPath| dir.child(name);
    let (Ok(draft), Ok(page)) = (below(text!(RelPath, "drafts")), below(text!(RelPath, "public"))) else {
        return usage(&format!("`{name}` is not a name of a draft"));
    };
    Start::Run { command: Publication { draft, page }, plan: Plan(vec![root]) }
}

/// The pass of `publish`: in this run, the library answered that the page is durable.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Published(RunId);
impl Pass for Published { fn run(&self) -> RunId { self.0 } }
pub fn published(answer: &Answer, run: RunId) -> Option<Published> { (*answer == Answer::Done).then_some(Published(run)) }

#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub enum State {
    Ready,
    Reading { run: RunId, page: RelPath },
    MakingRoom { run: RunId, page: RelPath, bytes: Vec<u8> },
    Publishing { run: RunId },
    Saying(Exit<Published>),
    Off,
}

pub struct Publisher;
impl Kernel for Publisher {
    type State = State;
    type Command = Publication;
    type Event = Never;
    type Pass = Published;
    const ROOTS: &'static [Root] = &[
        Root::Dir { slot: SITE, from: From::Fixed("."), rights: Rights::Write },
        Root::Dir { slot: SITE, from: From::Argument, rights: Rights::Write },
    ];
    fn start(inv: &Invocation) -> Start<Publication> { start(inv) }
    fn owes(_: &Publication) -> Owes { Owes::APass }
    fn decode(_: RawEvent) -> Option<Never> { None }
    fn init(_: &mut Issuer) -> State { State::Ready }
    fn step(state: State, input: Input<Publication, Never>) -> (State, Action<Published>) {
        let say = |exit, text: &str| (State::Saying(exit), Action::Do(Request::Print { to: Stream::Err, text: format!("{text}\n") }));
        let stop = |text: &str| say(Exit::Failed(Failure::ERROR), text);
        match (state, input) {
            (State::Ready, Input::Start { command: Publication { draft, page }, run }) => {
                (State::Reading { run, page }, Action::Do(Request::Read { dir: SITE, path: draft }))
            }
            (State::Ready, _) => stop("the directory cannot be opened"),
            (State::Reading { run, page }, Input::Answer(Answer::Bytes(file))) => match parse(&file) {
                None => stop("the draft cannot be understood"),
                Some((draft, _)) if !may_publish(&draft) => {
                    say(Exit::Failed(Failure::NO), if draft.blocked { "not published: the draft is blocked" } else { "not published: the draft is not approved" })
                }
                Some((_, bytes)) => {
                    (State::MakingRoom { run, page, bytes: bytes.to_vec() }, Action::Do(Request::CreateDir { dir: SITE, path: text!(RelPath, "public") }))
                }
            },
            (State::Reading { .. }, Input::Answer(Answer::Failed(Error::NotFound))) => stop("there is no such draft"),
            (State::Reading { .. }, _) => stop("the draft cannot be read"),
            // The directory is there from the second publication on.
            (State::MakingRoom { run, page, bytes }, Input::Answer(Answer::Done | Answer::Failed(Error::Exists))) => {
                (State::Publishing { run }, Action::Do(Request::Publish(Publish { dir: SITE, path: page, bytes })))
            }
            (State::MakingRoom { .. }, _) => stop("not published: there is no directory for it"),
            (State::Publishing { run }, Input::Answer(answer)) => match published(&answer, run) {
                Some(pass) => (State::Saying(Exit::Passed(pass)), Action::Do(Request::Print { to: Stream::Out, text: "published\n".into() })),
                // The old page or the new one is there, whole; which one will last is not known.
                None => stop("the publication could not be confirmed"),
            },
            (State::Publishing { .. }, _) => stop("the publication could not be confirmed"),
            // What was done stays done when nobody can be told.
            (State::Saying(exit), _) => (State::Off, Action::Exit(exit)),
            (State::Off, _) => (State::Off, Action::Exit(Exit::Failed(Failure::ERROR))),
        }
    }
}

/// What the claims remember of a run: the draft that was read, and every page that was asked for.
#[derive(Debug, Default, PartialEq, Eq, Hash, Data)]
pub struct Asked { pub read: Option<(Draft, Vec<u8>)>, pub pages: Vec<Vec<u8>>, pub changes: usize }
impl History<Publisher> for Asked {
    fn begin() -> Asked { Asked::default() }
    fn told(mut self, input: &Input<Publication, Never>, action: &Action<Published>) -> Asked {
        if let Input::Answer(Answer::Bytes(file)) = input { self.read = parse(file).map(|(draft, page)| (draft, page.to_vec())); }
        match action {
            Action::Do(Request::Publish(p)) => { self.pages.push(p.bytes.clone()); self.changes += 1; }
            Action::Do(Request::CreateDir { .. }) => self.changes += 1,
            _ => {}
        }
        self
    }
}
/// Only the page of a draft that may go out is ever asked for, and for any other draft nothing is changed at all.
#[tauten::invariant(of = Publisher, history = Asked)]
pub fn only_what_may_go_out<W>(_: &Config<Publisher, W>, h: &Asked) -> bool {
    match &h.read {
        Some((draft, page)) if may_publish(draft) => h.pages.iter().all(|p| p == page),
        _ => h.changes == 0,
    }
}
