//! The rules on facts written by hand: what no small program shows, such as a limit that is passed or facts of another compiler.
use std::collections::BTreeSet;
use tauten_facts::*;
use tauten_rules::{Answer, BUILT_IN, Cause, Judged, Lists, Outcome, Sources, Unit, answer, check, judge};

fn lists() -> Lists { Lists::built_in().unwrap() }

/// A kernel with one function `f`, which takes nothing, returns a `bool` and does nothing.
fn clean() -> Facts {
    let (def, place) = (DefId(0), Place { file: FileId(0), line: 1 });
    Facts {
        header: Header {
            kernel: true,
            package: "p".into(),
            unit: "p-1".into(),
            toolchain: lists().toolchain().into(),
            reader: "r".into(),
            build: Build { target: "here".into(), cfg: vec!["unix".into()], overflow_checks: true, panic: "unwind".into() },
            environment: vec![],
            beside: vec![],
        },
        files: vec!["src/lib.rs".into()],
        crates: vec![
            Crate { name: "p".into(), id: 7, came_with_the_compiler: false },
            Crate { name: "core".into(), id: 8, came_with_the_compiler: true },
        ],
        defs: vec![Def { krate: CrateId(0), path: "f".into(), printed: "f".into() }],
        types: vec![Type { kind: "TyKind::Bool".into(), printed: "bool".into(), source: "bool".into(), adt: None, unique: false, parts: Some(Parts::Are(vec![])) }],
        constructs: vec![],
        given: vec![],
        bodies: vec![body(def)],
        functions: vec![Function { body: BodyId(0), at: place, derived: false, exported: true, marked: false, open: false, takes: vec![], returns: TypeId(0) }],
        constants: vec![],
        direct: vec![],
        implementations: vec![],
        written: vec![],
        items: vec![],
    }
}

fn body(def: DefId) -> Body {
    Body { def, within: def, constant: false, code: Code::Read, derived: false, cyclic: false, shared_check: false, uses: vec![], next: vec![] }
}

fn unit(f: &Facts) -> Unit {
    match check(&write(f).unwrap(), &lists()).unwrap() {
        Outcome::Kernel(u) => u,
        other => panic!("{other:?}"),
    }
}
fn only(f: &Facts) -> Judged { unit(f).functions.remove(0) }
fn causes(f: &Facts) -> Vec<Cause> {
    let f = only(f);
    assert_eq!(f.accepted, f.own.is_empty() && f.below.is_empty() && f.signature.is_empty());
    f.own.iter().chain(&f.below).chain(&f.signature).map(|r| r.cause).collect()
}

#[test]
fn a_function_that_does_nothing_is_accepted() {
    assert!(only(&clean()).accepted);
    assert!(unit(&clean()).accepted);
}

#[test]
fn facts_of_an_older_format_are_refused_and_not_read() {
    let mut bytes = write(&clean()).unwrap();
    bytes[8..12].copy_from_slice(&(FORMAT - 1).to_le_bytes());
    bytes.truncate(12);
    bytes.extend([0xff; 64]);
    assert_eq!(check(&bytes, &lists()), Err(FactError::Format { found: FORMAT - 1 }));
}

#[test]
fn nothing_is_said_of_a_crate_without_the_mark_or_of_another_compiler() {
    let mut f = clean();
    f.header.kernel = false;
    assert_eq!(judge(&f, &lists()), Outcome::NotAKernel);
    let mut f = clean();
    f.header.toolchain = "1.0.0".into();
    assert!(matches!(judge(&f, &lists()), Outcome::OtherToolchain { .. }));
}

#[test]
fn a_body_that_was_not_read_is_refused() {
    for (code, cause) in [(Code::Missing, Cause::NoBody), (Code::PastTheLimit, Cause::Limit), (Code::Unread, Cause::Limit)] {
        let mut f = clean();
        f.bodies[0].code = code;
        assert_eq!(causes(&f), [cause]);
    }
}

#[test]
fn what_the_compiler_did_not_settle_is_refused() {
    for (what, cause) in [(Open::Call, Cause::OpenCall), (Open::EndOrTable, Cause::OpenEnd), (Open::Type, Cause::OpenType)] {
        let mut f = clean();
        f.bodies[0].uses.push(Use { what: What::Unsettled { what, why: "open".into() }, at: Place { file: FileId(0), line: 2 } });
        assert_eq!(causes(&f), [cause]);
    }
}

#[test]
fn a_construct_or_a_kind_of_type_without_a_line_is_refused() {
    let mut f = clean();
    f.constructs.push(Construct { name: "Rvalue::New".into(), holds: vec![] });
    f.bodies[0].uses.push(Use { what: What::Construct(ConstructId(0)), at: Place { file: FileId(0), line: 2 } });
    assert_eq!(causes(&f), [Cause::Construct]);
    let mut f = clean();
    f.types[0].kind = "TyKind::New".into();
    assert_eq!(causes(&f), [Cause::Signature]);
}

#[test]
fn a_name_of_the_library_helps_only_in_the_library() {
    let listed = lists().definitions().iter().find(|d| d.1 == "core::option::{impl#0}::is_some").expect("a listed function").1.clone();
    let path = listed.strip_prefix("core::").unwrap().to_owned();
    for (krate, expected) in [(CrateId(1), vec![]), (CrateId(0), vec![Cause::UnlistedFunction])] {
        let mut f = clean();
        f.crates[0].name = "core".into();
        f.defs.push(Def { krate, path: path.clone(), printed: "is_some".into() });
        f.given.push(vec![]);
        let what = What::Calls { def: DefId(1), given: GivenId(0), lookups: vec![] };
        f.bodies[0].uses.push(Use { what, at: Place { file: FileId(0), line: 2 } });
        assert_eq!(causes(&f), expected);
    }
}

#[test]
fn an_overflow_check_that_two_crates_share_is_refused_where_their_options_may_differ() {
    let mut f = clean();
    f.defs.push(Def { krate: CrateId(1), path: "g".into(), printed: "g".into() });
    f.bodies.push(Body { shared_check: true, ..body(DefId(1)) });
    f.bodies[0].next.push(Edge { to: BodyId(1), at: Place { file: FileId(0), line: 2 }, call: true });
    assert!(only(&f).accepted);
    f.header.beside = vec![CrateId(0)];
    assert_eq!(causes(&f), [Cause::SharedCheck]);
}

#[test]
fn an_item_refuses_the_unit_and_not_its_functions() {
    for name in ["no_mangle", "made-up"] {
        let mut f = clean();
        f.items.push(Item { name: name.into(), at: None });
        let u = unit(&f);
        assert!(!u.accepted && u.refused() && u.functions[0].accepted, "{u:?}");
    }
}

#[test]
fn a_build_in_which_a_check_has_no_effect_is_not_judged() {
    let said = |change: fn(&mut Build)| {
        let mut f = clean();
        change(&mut f.header.build);
        tauten_rules::not_judged(&f).len()
    };
    assert_eq!(said(|_| {}), 0);
    assert_eq!(said(|b| b.panic = "abort".into()), 0);
    assert_eq!(said(|b| b.overflow_checks = false), 1);
    assert_eq!(said(|b| b.panic = "immediate-abort".into()), 1);
}

#[test]
fn a_crate_in_the_program_of_a_kernel_is_a_kernel_of_the_same_run() {
    let mut f = clean();
    f.crates.push(Crate { name: "q".into(), id: 9, came_with_the_compiler: false });
    f.header.beside = vec![CrateId(2)];
    let mut q = clean();
    q.crates[0] = Crate { name: "q".into(), id: 9, came_with_the_compiler: false };
    assert!(tauten_rules::not_a_leaf(&[&f, &q]).is_empty());
    // The name does not do: another crate with it has another identity.
    q.crates[0].id = 10;
    for all in [vec![&f], vec![&f, &q]] {
        let found = tauten_rules::not_a_leaf(&all);
        assert!(found.len() == 1 && found[0].text.contains("the crate `q` in its program"), "{found:?}");
    }
}

#[test]
fn what_nobody_looked_into_owes_a_law() {
    let adt = |fields| Adt { def: DefId(1), union: false, cell: false, variants: 1, arguments: vec![], fields, order: None };
    let owes = |fields: Option<Vec<TypeId>>| {
        let mut f = clean();
        f.defs.push(Def { krate: CrateId(1), path: "S".into(), printed: "S".into() });
        f.types.push(Type { kind: "TyKind::Uint".into(), printed: "u32".into(), source: "u32".into(), ..f.types[0].clone() });
        f.types.push(Type { kind: "TyKind::Adt".into(), printed: "S".into(), source: "S".into(), adt: Some(adt(fields)), ..f.types[0].clone() });
        f.functions[0].returns = TypeId(2);
        tauten_rules::duties(&f, &[]).owes.len()
    };
    assert_eq!(owes(Some(vec![TypeId(1)])), 0);
    assert_eq!(owes(Some(vec![TypeId(1), TypeId(0)])), 1);
    assert_eq!(owes(None), 1);
}

#[test]
fn the_answer_needs_a_function_in_every_marked_package() {
    let marked = |names: &[&str]| names.iter().map(|n| n.to_string()).collect::<BTreeSet<_>>();
    let good = unit(&clean());
    assert_eq!(answer(&marked(&["p"]), &[good.clone()]), Answer::Accepted);
    assert_eq!(answer(&marked(&["p", "q"]), &[good.clone()]), Answer::NothingJudged(vec!["q".into()]));
    assert_eq!(answer(&marked(&[]), &[]), Answer::NothingJudged(vec![]));
    let mut f = clean();
    f.functions.clear();
    assert!(!unit(&f).accepted);
    assert_eq!(answer(&marked(&["p"]), &[unit(&f)]), Answer::NothingJudged(vec!["p".into()]));
    f.items.push(Item { name: "no_mangle".into(), at: None });
    assert_eq!(answer(&marked(&["p", "q"]), &[unit(&f), good]), Answer::Refused);
}

#[test]
fn a_list_with_a_line_that_is_not_understood_is_no_list() {
    let wrong = |line: &str| Lists::parse(Sources { functions: &format!("{}{line}\n", BUILT_IN.functions), ..BUILT_IN }).map(|_| ()).unwrap_err().why;
    assert!(wrong("a::b\tlisted\tfs_wrte\tno\ta::b\twhy").contains("fs_wrte"));
    assert!(wrong("a::b\tlisted\t-\tno\ta::b").contains("fields"));
    assert!(wrong("a::b\tlisted\t-\tno\ta::b\t ").contains("no reason"));
    let twice = "a::b\tlisted\t-\tno\ta::b\twhy";
    assert!(wrong(&format!("{twice}\n{twice}")).contains("two lines"));
    let constructs = format!("{}Rvalue::New\twhen\t-\t-\twhy\n", BUILT_IN.constructs);
    assert!(Lists::parse(Sources { constructs: &constructs, ..BUILT_IN }).is_err());
    assert!(Lists::parse(Sources { functions: "definition\tstatus\teffects\tendless\tprinted\twhy\n", ..BUILT_IN }).is_err());
}
