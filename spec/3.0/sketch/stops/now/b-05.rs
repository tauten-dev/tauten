// A directory to change, one to read, a program and the terminal, in one list.
use tauten::design::*;
pub const ROOTS: &[Root] = &[
    Root::Dir { slot: Slot("repo"), from: From::Argument, rights: Rights::Write },
    Root::Dir { slot: Slot("policy"), from: From::BesideArgument, rights: Rights::Read },
    Root::Program { slot: Slot("engine"), name: "engine" },
    Root::Terminal,
];
