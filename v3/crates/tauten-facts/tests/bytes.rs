//! Whatever is wrong with the bytes is an error, and never facts without findings.
use tauten_facts::*;

fn small() -> Facts {
    let (def, file) = (DefId(0), FileId(0));
    Facts {
        header: Header {
            kernel: true,
            package: "p".into(),
            unit: "p-1".into(),
            toolchain: "t".into(),
            reader: "r".into(),
            build: Build { target: "here".into(), cfg: vec!["unix".into()], overflow_checks: true, panic: "unwind".into() },
            environment: vec![("A".into(), None)],
            beside: vec![CrateId(0)],
        },
        files: vec!["src/lib.rs".into()],
        crates: vec![Crate { name: "p".into(), id: 7, came_with_the_compiler: false }],
        defs: vec![Def { krate: CrateId(0), path: "f".into(), printed: "f".into() }],
        types: vec![Type { kind: "TyKind::Bool".into(), printed: "bool".into(), source: "bool".into(), adt: None, unique: false, parts: Some(Parts::Are(vec![])) }],
        constructs: vec![],
        given: vec![],
        bodies: vec![Body {
            def,
            within: def,
            constant: false,
            code: Code::Read,
            derived: false,
            cyclic: false,
            shared_check: false,
            uses: vec![],
            next: vec![Edge { to: BodyId(0), at: Place { file, line: 1 }, call: true }],
        }],
        functions: vec![Function { body: BodyId(0), at: Place { file, line: 1 }, derived: false, exported: true, marked: false, open: false, takes: vec![], returns: TypeId(0) }],
        constants: vec![Constant { body: BodyId(0), at: Place { file, line: 2 }, holds: TypeId(0), open: false }],
        direct: vec![Direct { law: BodyId(0), to: BodyId(0), source: Some("crate::f".into()), unique: vec![] }],
        implementations: vec![Implementation { at: Spot { file, byte: 3 }, of: Some(def) }],
        written: vec![(def, Spot { file, byte: 7 })],
        items: vec![],
    }
}

#[test]
fn what_is_written_is_read() {
    let bytes = write(&small()).unwrap();
    assert_eq!(read(&bytes).unwrap(), small());
}

#[test]
fn another_format_is_refused_before_anything_is_read() {
    let mut bytes = write(&small()).unwrap();
    for found in [0, FORMAT - 1, FORMAT + 1] {
        bytes[8..12].copy_from_slice(&found.to_le_bytes());
        assert_eq!(read(&bytes), Err(FactError::Format { found }));
        // What follows is no row of any format, and that does not change the answer.
        assert_eq!(read(&[&bytes[..12], &[0xff; 40]].concat()), Err(FactError::Format { found }));
    }
}

#[test]
fn every_part_of_a_file_is_an_error() {
    let bytes = write(&small()).unwrap();
    for n in 0..bytes.len() {
        assert!(read(&bytes[..n]).is_err(), "the first {n} bytes of {}", bytes.len());
    }
    assert_eq!(read(&[bytes.as_slice(), &[0]].concat()), Err(FactError::TooLong(1)));
    assert_eq!(read(b"something else entirely"), Err(FactError::NotFacts));
}

#[test]
fn a_row_that_is_not_there_is_an_error() {
    let mut f = small();
    f.bodies[0].next[0].to = BodyId(1);
    assert_eq!(write(&f), Err(FactError::Dangling("bodies")));
    let mut f = small();
    f.defs[0].krate = CrateId(1);
    assert_eq!(write(&f), Err(FactError::Dangling("crates")));
    let mut f = small();
    f.functions[0].returns = TypeId(1);
    assert_eq!(write(&f), Err(FactError::Dangling("types")));
    let mut f = small();
    f.constants[0].holds = TypeId(1);
    assert_eq!(write(&f), Err(FactError::Dangling("types")));
    let mut f = small();
    f.written[0].0 = DefId(1);
    assert_eq!(write(&f), Err(FactError::Dangling("defs")));
    let mut f = small();
    f.written[0].1.file = FileId(1);
    assert_eq!(write(&f), Err(FactError::Dangling("files")));
    let mut f = small();
    f.bodies[0].code = Code::Missing;
    assert!(matches!(write(&f), Err(FactError::Rows(_))), "a body that was not read says nothing");
}

#[test]
fn what_the_compiler_made_is_read_as_it_was_written() {
    let made = Made { rows: vec![Row { definition: "f".into(), text: "body".into(), at: "src/lib.rs:1".into() }], features: vec!["a".into()] };
    let bytes = write_made(&made).unwrap();
    assert_eq!(read_made(&bytes).unwrap(), made);
    for n in 0..bytes.len() {
        assert!(read_made(&bytes[..n]).is_err(), "the first {n} bytes of {}", bytes.len());
    }
    assert!(read_made(&write(&small()).unwrap()).is_err() && read(&bytes).is_err(), "the one is not taken for the other");
}
