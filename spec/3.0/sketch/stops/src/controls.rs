//! Faults that the first decisions let through, each on the interface as it stood and on the design's.
use std::{fs, io::Read, path::Path};
use tauten::design::{self, *};

/// Says that all is well, and looks at nothing. Every outcome of its `start` has a case: help, a bad argument, a check.
struct Liar;
const FINE: &str = "0 claims, 0 accepted\n";
impl Kernel for Liar {
    type State = ();
    type Command = ();
    type Event = Never;
    type Pass = Never;
    const ROOTS: &'static [Root] = &[];
    fn owes((): &()) -> Owes { Owes::APass }
    fn start(_: &Invocation) -> Start<()> { Start::End(End::Told(FINE.into())) }
    fn decode(_: RawEvent) -> Option<Never> { None }
    fn init(_: &mut Issuer) {}
    fn step((): (), _: Input<(), Never>) -> ((), Action<Never>) { ((), Action::Exit(Exit::Done)) }
}
impl sketch_proposed::Product for Liar {
    type State = ();
    type Command = ();
    fn configure(_: &sketch_proposed::RawArgs, _: &sketch_proposed::RawEnv) -> Result<sketch_proposed::Plan<()>, sketch_proposed::Early> {
        Err(sketch_proposed::Early { to: sketch_proposed::Stream::Out, text: sketch_proposed::Text(FINE.into()), status: sketch_proposed::Status(0) })
    }
    fn init() {}
    fn step((): &(), _: sketch_proposed::Input<()>) -> ((), sketch_proposed::Action) { ((), sketch_proposed::Action::Wait) }
}
/// The same one request later.
struct LaterLiar;
impl Kernel for LaterLiar {
    type State = ();
    type Command = ();
    type Event = Never;
    type Pass = Never;
    const ROOTS: &'static [Root] = &[];
    fn owes((): &()) -> Owes { Owes::APass }
    fn start(_: &Invocation) -> Start<()> { Start::Run { command: (), plan: Plan::default() } }
    fn decode(_: RawEvent) -> Option<Never> { None }
    fn init(_: &mut Issuer) {}
    fn step((): (), _: Input<(), Never>) -> ((), Action<Never>) { ((), Action::Exit(Exit::Done)) }
}

/// A page whose file already has the name that publication would write first: what a rename that an earlier start left
/// pending leads to. Says what somebody reads who opened the page before.
fn in_place(dir: &Path, beside: &str, publish: impl FnOnce()) -> String {
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir.join("drafts")).unwrap();
    fs::create_dir_all(dir.join("public")).unwrap();
    fs::write(dir.join("drafts/note"), "approved\n\nnew").unwrap();
    fs::write(dir.join("public/note"), "old").unwrap();
    fs::hard_link(dir.join("public/note"), dir.join("public").join(beside)).unwrap();
    let mut open = fs::File::open(dir.join("public/note")).unwrap();
    publish();
    assert_eq!(fs::read_to_string(dir.join("public/note")).unwrap(), "new");
    let mut text = String::new();
    open.read_to_string(&mut text).unwrap();
    if text == "old" { "old, whole".into() } else { "written in place".into() }
}

/// How often the compiled form of these items makes a pointer to a function, or calls through one.
fn pointers(items: &str) -> usize {
    let dir = crate::built().join("sketch-out");
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("refined.rs"), format!("extern crate tauten_iface as tauten;\n{items}")).unwrap();
    let ran = std::process::Command::new("rustc").current_dir(&dir)
        .args(["--edition", "2024", "--crate-type", "lib", "--emit", "mir", "-o", "refined.mir", "--cfg", "tauten_reader", "refined.rs"])
        .arg("--extern").arg(format!("tauten_iface={}", crate::built().join("libtauten_iface.rlib").display()))
        .arg("-L").arg(format!("dependency={}", crate::built().join("deps").display())).output().unwrap();
    assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
    fs::read_to_string(dir.join("refined.mir")).unwrap().lines().filter(|l| l.contains("ClosureFnPointer") || l.contains("ReifyFnPointer")).count()
}
/// What `refined` generated before, for one type.
const BY_POINTER: &str = "pub struct Even(u8); impl Even { pub fn try_new(inner: u8) -> Result<Self, tauten::Refused> { let pred: fn(&u8) -> bool = |n: &u8| *n % 2 == 0; if pred(&inner) { Ok(Self(inner)) } else { Err(tauten::Refused) } } }";
const BY_NAME: &str = "#[tauten::refined(|n: &u8| *n % 2 == 0)] pub struct Even(u8);";

pub fn run() -> bool {
    let inv = |word: &str| Invocation { args: vec![word.into()], ..Invocation::default() };
    let memory = || sketch_proposed::testing::Memory::default();
    let before = sketch_proposed::run::<Liar>(&sketch_proposed::RawArgs(vec![sketch_proposed::Text("check".into())]), &sketch_proposed::RawEnv(vec![]), &mut sketch_proposed::mem::Mem::default());
    let now = [design::drive::<Liar>(&inv("check"), &mut memory()), design::drive::<LaterLiar>(&inv("check"), &mut memory()), design::drive::<Liar>(&inv("--help"), &mut memory())].map(Status::number);
    println!("a program that is asked for a check, looks at nothing and says that all is well:");
    println!("  first probe, at its start: status {}", before.unwrap().0);
    println!("  design, at its start:      status {}", now[0]);
    println!("  design, in its run:        status {}", now[1]);
    println!("  design, asked for help:    status {}", now[2]);

    let dir = crate::built().join("sketch-in-place");
    let page = dir.join("public/note");
    let old = in_place(&dir, "note.tmp", || sketch_proposed::real::publish(&page, b"new").unwrap());
    let new = in_place(&dir, "note.tauten-0", || {
        let ended = std::process::Command::new(crate::built().join("sketch-draft")).args(["publish", "note"]).current_dir(&dir).output().unwrap();
        assert!(ended.status.success());
    });
    println!("the name to write first is already a name of the page; who had the page open reads:");
    println!("  a request that makes or cuts the file: {old}");
    println!("  a request that only makes a new file:  {new}");
    let (by_pointer, by_name) = (pointers(BY_POINTER), pointers(BY_NAME));
    println!("the constructor that `refined` generates, in compiled form, calls its predicate:");
    println!("  as it was generated before: {}", if by_pointer > 0 { "through a pointer" } else { "by its name" });
    println!("  as it is generated now:     {}", if by_name > 0 { "through a pointer" } else { "by its name" });
    by_pointer > 0 && by_name == 0 && (before.unwrap().0, now) == (0, [70, 70, 0]) && old == "written in place" && new == "old, whole"
}
