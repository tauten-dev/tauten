//! Every line of a list names something that the compiler has: a line for nothing would look like a rule and be none.
mod common;
use common::reader;
use std::collections::BTreeSet;
use tauten_rules::{BUILT_IN, Lists, Sources};

fn without_a_definition(lists: &Lists) -> Vec<String> {
    let sysroot = std::process::Command::new("rustc").args(["--print", "sysroot"]).output().unwrap();
    let all = reader(&["--definitions", String::from_utf8(sysroot.stdout).unwrap().trim()]);
    let all: BTreeSet<&str> = all.lines().collect();
    assert!(all.len() > 30_000, "{}", all.len());
    let names = lists.definitions().iter().map(|(kind, definition, printed)| format!("{kind}\t{definition}\t{printed}"));
    names.filter(|l| !all.contains(l.as_str())).collect()
}

#[test]
fn every_line_names_a_definition_of_the_library() {
    let lists = Lists::built_in().unwrap();
    assert!(lists.definitions().len() > 500, "{}", lists.definitions().len());
    assert_eq!(without_a_definition(&lists), Vec::<String>::new());

    let more = format!("{}core::nowhere::gone\tlisted\t-\tno\tstd::gone\tmade up\n", BUILT_IN.functions);
    let lists = Lists::parse(Sources { functions: &more, ..BUILT_IN }).unwrap();
    assert_eq!(without_a_definition(&lists), ["fn\tcore::nowhere::gone\tstd::gone"]);
}

#[test]
fn the_constructs_of_the_compiler_and_those_of_the_lists_are_the_same() {
    let all = reader(&["--constructs"]);
    let compiler: BTreeSet<&str> = all.lines().collect();
    let lists = Lists::built_in().unwrap();
    assert_eq!(compiler, lists.compiled_forms().collect::<BTreeSet<_>>());
}
