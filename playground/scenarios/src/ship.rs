//! The ship-planner trial (#112): an adapter for `cargo tauten proofs`.
//!
//! The law: on any generated project and any sequence of edits, a
//! `--level ship` run from the previous record gives the same result as a
//! `--level full` run on the same tree: claim identities, outcomes, badges,
//! assumptions, and each mutant's status, broken theorems and exact direct
//! witnesses. The full run is the oracle; there is no second planner.
//!
//! The project is generated from a [`Model`] (extracted-file layout,
//! declarations that call each other across files, claims, mutants) and
//! rendered to disk. A stand-in gate (a script in the project) answers each
//! mutant from a kill table the adapter computes from the model: what a real
//! gate's result would depend on (the closure of the claim's function, its
//! proof file, the mutant's definition, or for a mutant the project does not
//! define, a private gate setting; for an exact mutant, every Lean file).
//! No Lean runs. Verdicts are the kernel's; this module gathers facts.

use crate::digest;
use crate::engine::{Adapter, ControlSpec, Target};
use crate::env::Env;
use crate::planted::{Planted, fixture_dir};
use crate::proc::{Invocation, Limits, Ran, run};
use proptest::collection::vec;
use proptest::prelude::{Just, Strategy, any, prop_oneof};
use proptest::strategy::BoxedStrategy;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use tauten_check_kernel::campaign::Case;
use tauten_check_kernel::control::Expect;

/// The one property of the trial.
pub const PROP_AGREE: usize = 0;
/// Its name in result lines.
pub const PROP_AGREE_NAME: &str = "ship-equals-full";

/// A claimed function of the fixture's Rust crate and one site of it.
struct Root {
    name: &'static str,
    before: &'static str,
    after: &'static str,
}

const ROOTS: [Root; 4] = [
    Root {
        name: "add_capped",
        before: "if a > u32::MAX - b { u32::MAX } else { a + b }",
        after: "a + b",
    },
    Root {
        name: "first_or_zero",
        before: "values[0]",
        after: "values[1]",
    },
    Root {
        name: "double",
        before: "a * 2",
        after: "a * 4",
    },
    Root {
        name: "latest",
        before: "if seen >= stored { seen } else { stored }",
        after: "stored",
    },
];

/// One extracted declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decl {
    /// The extracted file it lives in (modulo the file count).
    pub file: u8,
    /// Its body.
    pub tag: u8,
    /// Calls to the declarations `1 + offset` after it (when they exist).
    pub calls: Vec<u8>,
}

/// One mutant of a claim.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mutant {
    /// Whether `claims.toml` defines it (else the gate does, privately).
    pub defined: bool,
    /// Whether its kill needs an exact `direct` set.
    pub exact: bool,
    /// Its definition.
    pub def: u8,
    /// The gate's private setting for it.
    pub private: u8,
}

/// One claim, on the root declaration of the same index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    /// Its proof file.
    pub proof: u8,
    /// Its mutants.
    pub mutants: Vec<Mutant>,
}

/// A generated project.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Model {
    /// Extracted files (1 to 3).
    pub files: u8,
    /// Declarations; the first `claims.len()` are the claimed functions.
    pub decls: Vec<Decl>,
    /// Claims.
    pub claims: Vec<Claim>,
    /// A Lean file no claim mentions.
    pub extra: u8,
    /// The toolchain pin.
    pub toolchain: u8,
}

/// One edit; indices wrap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Edit {
    /// Change a declaration's body.
    Body(usize),
    /// Move a declaration to another extracted file.
    Move(usize, u8),
    /// Change a mutant's definition.
    MutantDef(usize, usize),
    /// Change the gate's private setting of a mutant.
    Private(usize, usize),
    /// Define or undefine a mutant.
    Toggle(usize, usize),
    /// Change a claim's proof file.
    Proof(usize),
    /// Change the unrelated Lean file.
    Extra,
    /// Change the toolchain pin.
    Toolchain,
}

/// A case: a project and the edits applied to it one after another.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scenario {
    /// The starting project.
    pub model: Model,
    /// The edits.
    pub edits: Vec<Edit>,
}

fn wrap(i: usize, n: usize) -> usize {
    i.checked_rem(n).unwrap_or(0)
}

impl Model {
    fn files(&self) -> usize {
        usize::from(self.files.clamp(1, 3))
    }

    fn name(&self, i: usize) -> String {
        match ROOTS.get(i).filter(|_| i < self.claims.len()) {
            Some(root) => root.name.to_string(),
            None => format!("helpers.h{i}"),
        }
    }

    fn callees(&self, i: usize) -> Vec<usize> {
        let mut out = BTreeSet::new();
        for off in self.decls.get(i).map_or(&[][..], |d| d.calls.as_slice()) {
            let j = i.saturating_add(1).saturating_add(usize::from(*off));
            if j < self.decls.len() {
                out.insert(j);
            }
        }
        out.into_iter().collect()
    }

    fn closure(&self, root: usize) -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        let mut todo = vec![root];
        while let Some(i) = todo.pop() {
            if seen.insert(i) {
                todo.extend(self.callees(i));
            }
        }
        seen
    }

    fn theorems(&self, c: usize) -> Vec<String> {
        let name = ROOTS.get(c).map_or("f", |r| r.name);
        (1..=3).map(|k| format!("Proofs.G.{name}_t{k}")).collect()
    }

    fn mutant_name(c: usize, j: usize) -> String {
        format!("m{c}{j}")
    }

    /// Apply `edit`.
    pub fn apply(&mut self, edit: &Edit) {
        let nd = self.decls.len();
        let nc = self.claims.len();
        let files = self.files;
        match edit {
            Edit::Body(i) => {
                if let Some(d) = self.decls.get_mut(wrap(*i, nd)) {
                    d.tag = d.tag.saturating_add(1);
                }
            }
            Edit::Move(i, f) => {
                if let Some(d) = self.decls.get_mut(wrap(*i, nd)) {
                    d.file = f.checked_rem(files.clamp(1, 3)).unwrap_or(0);
                }
            }
            Edit::MutantDef(c, j) | Edit::Private(c, j) | Edit::Toggle(c, j) => {
                if let Some(claim) = self.claims.get_mut(wrap(*c, nc)) {
                    let n = claim.mutants.len();
                    if let Some(m) = claim.mutants.get_mut(wrap(*j, n)) {
                        match edit {
                            Edit::MutantDef(..) if m.defined => m.def = m.def.saturating_add(1),
                            Edit::Private(..) => m.private = m.private.saturating_add(1),
                            Edit::Toggle(..) => m.defined = !m.defined,
                            Edit::MutantDef(..)
                            | Edit::Body(_)
                            | Edit::Move(..)
                            | Edit::Proof(_)
                            | Edit::Extra
                            | Edit::Toolchain => {}
                        }
                    }
                }
            }
            Edit::Proof(c) => {
                if let Some(claim) = self.claims.get_mut(wrap(*c, nc)) {
                    claim.proof = claim.proof.saturating_add(1);
                }
            }
            Edit::Extra => self.extra = self.extra.saturating_add(1),
            Edit::Toolchain => self.toolchain = self.toolchain.saturating_add(1),
        }
    }

    fn decl_text(&self, i: usize) -> String {
        let tag = self.decls.get(i).map_or(0, |d| d.tag);
        let mut s = format!(
            "def {} (a : Std.U32) : Result Std.U32 := do\n",
            self.name(i)
        );
        for (n, j) in self.callees(i).iter().enumerate() {
            s.push_str(&format!("  let c{n} ← sub_kernel.{} a\n", self.name(*j)));
        }
        s.push_str(&format!("  ok (a + {tag}#u32)\n\n"));
        s
    }

    /// The generated files, project-relative path -> text.
    #[must_use]
    pub fn render(&self) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        for k in 0..self.files() {
            let path = if k == 0 {
                "proofs/Extracted/SubKernel.lean".to_string()
            } else {
                format!("proofs/Extracted/SubKernel/Part{k}.lean")
            };
            let mut text = String::from(
                "module\npublic import Aeneas\n@[expose] public section\nopen Aeneas Aeneas.Std Result ControlFlow Error\n\nnamespace sub_kernel\n\n",
            );
            for (i, d) in self.decls.iter().enumerate() {
                if usize::from(d.file).checked_rem(self.files()) == Some(k) {
                    text.push_str(&self.decl_text(i));
                }
            }
            text.push_str("end sub_kernel\n");
            out.insert(path, text);
        }
        let mut toml = String::from(
            "version = 2\n\n[gate]\ncommand = [\"python3\", \"fake_gate.py\"]\ntry = [\"python3\", \"fake_gate.py\", \"only\"]\ncrates = [\"sub-kernel\"]\n",
        );
        let mut defs = String::new();
        for (c, claim) in self.claims.iter().enumerate() {
            let root = ROOTS.get(c).map_or("f", |r| r.name);
            let names: Vec<String> = (0..claim.mutants.len())
                .map(|j| format!("\"{}\"", Self::mutant_name(c, j)))
                .collect();
            let theorems: Vec<String> = self
                .theorems(c)
                .iter()
                .map(|t| format!("\"{t}\""))
                .collect();
            toml.push_str(&format!("\n[[claim]]\ncrate = \"sub-kernel\"\nfile = \"sub-kernel/src/lib.rs\"\nfunction = \"{root}\"\nlean = \"sub_kernel.{root}\"\ntheorems = [{}]\nmutants = [{}]\n",
                theorems.join(", "),
                names.join(", ")
            ));
            let proof = format!(
                "import Extracted.SubKernel\nnamespace Proofs.G\ntheorem {root}_t1 : True := trivial\ntheorem {root}_t2 : True := trivial\ntheorem {root}_t3 : True := trivial\n-- proof {}\nend Proofs.G\n",
                claim.proof
            );
            out.insert(format!("proofs/Proofs/{root}.lean"), proof);
            for (j, m) in claim.mutants.iter().enumerate().filter(|(_, m)| m.defined) {
                let (before, after) = ROOTS.get(c).map_or(("", ""), |r| (r.before, r.after));
                let direct = if m.exact {
                    format!(
                        "direct = [\"{}\"]\n",
                        self.theorems(c).first().map_or("", |t| t)
                    )
                } else {
                    String::new()
                };
                defs.push_str(&format!("\n[[mutant]]\nname = \"{}\"\nfile = \"sub-kernel/src/lib.rs\"\nbefore = \"{before}\"\nafter = \"{after} /* {} */\"\n{direct}",
                    Self::mutant_name(c, j),
                    m.def
                ));
            }
        }
        toml.push_str(&defs);
        out.insert("proofs/claims.toml".to_string(), toml);
        out.insert(
            "proofs/Proofs/Extra.lean".to_string(),
            format!(
                "namespace Proofs.G\ntheorem extra : True := trivial\n-- extra {}\nend Proofs.G\n",
                self.extra
            ),
        );
        let mut tool = String::from("leanprover/lean4:v4.0.0\n");
        for n in 0..self.toolchain {
            tool.push_str(&format!("# pin {n}\n"));
        }
        out.insert("proofs/lean-toolchain".to_string(), tool);
        let private: Vec<String> = self
            .claims
            .iter()
            .enumerate()
            .flat_map(|(c, claim)| {
                claim
                    .mutants
                    .iter()
                    .enumerate()
                    .map(move |(j, m)| format!("{} {}", Self::mutant_name(c, j), m.private))
            })
            .collect();
        // A definition tauten cannot see: outside `proofs/`, whose files are
        // gate inputs since #91 (a mutant defined in a module `mutants.py`
        // imports is the real case, #78).
        out.insert("private.txt".to_string(), private.join("\n"));
        out.insert("kills.json".to_string(), self.kills());
        out
    }

    /// What a real gate's answer for each mutant would depend on.
    fn kills(&self) -> String {
        let bits = |text: &str| u64::from_str_radix(&digest(text.as_bytes()), 16).unwrap_or(0);
        let tags = |ids: &BTreeSet<usize>| -> String {
            ids.iter()
                .map(|i| format!("d{i}:{};", self.decls.get(*i).map_or(0, |d| d.tag)))
                .collect()
        };
        let all: BTreeSet<usize> = (0..self.decls.len()).collect();
        let world = format!(
            "{}{}extra{}",
            tags(&all),
            self.claims
                .iter()
                .map(|c| format!("p{};", c.proof))
                .collect::<String>(),
            self.extra
        );
        let mut entries = Vec::new();
        for (c, claim) in self.claims.iter().enumerate() {
            let closure = tags(&self.closure(c));
            for (j, m) in claim.mutants.iter().enumerate() {
                let own = if m.defined {
                    format!("def{}", m.def)
                } else {
                    format!("private{}", m.private)
                };
                let key = format!("{closure}|proof{}|{own}", claim.proof);
                let mut mask = bits(&key).checked_rem(7).unwrap_or(0).saturating_add(1);
                let theorems = self.theorems(c);
                let mut direct: Vec<String> = Vec::new();
                if m.exact {
                    mask |= 1;
                    direct.extend(theorems.first().cloned());
                    if bits(&format!("{world}|{key}")) % 2 == 1 {
                        direct.push("Proofs.G.other".to_string());
                    }
                }
                let broken: Vec<String> = theorems
                    .iter()
                    .enumerate()
                    .filter(|(k, _)| mask & (1_u64 << k) != 0)
                    .map(|(_, t)| format!("\"{t}\""))
                    .collect();
                let direct: Vec<String> = direct.iter().map(|t| format!("\"{t}\"")).collect();
                entries.push(format!(
                    "\"{}\": {{\"status\": \"killed\", \"broken\": [{}], \"direct\": [{}]}}",
                    Self::mutant_name(c, j),
                    broken.join(", "),
                    direct.join(", ")
                ));
            }
        }
        format!("{{{}}}\n", entries.join(", "))
    }
}

impl Scenario {
    /// The project after the first `n` edits.
    fn after(&self, n: usize) -> Model {
        let mut m = self.model.clone();
        for e in self.edits.iter().take(n) {
            m.apply(e);
        }
        m
    }

    /// Well-formed, and every edit changes some byte of the project: an
    /// edit that changes nothing is a rejected case, never a pass.
    #[must_use]
    pub fn well_formed(&self) -> bool {
        let m = &self.model;
        if m.claims.is_empty() || m.claims.len() > ROOTS.len() || m.decls.len() < m.claims.len() {
            return false;
        }
        (0..self.edits.len())
            .all(|k| self.after(k).render() != self.after(k.saturating_add(1)).render())
    }

    fn text(&self) -> String {
        let m = &self.model;
        let mut s = format!(
            "files {}\nextra {}\ntoolchain {}\n",
            m.files, m.extra, m.toolchain
        );
        for (i, d) in m.decls.iter().enumerate() {
            let calls: Vec<String> = d.calls.iter().map(u8::to_string).collect();
            s.push_str(&format!(
                "decl {i} file={} tag={} calls={}\n",
                d.file,
                d.tag,
                calls.join(",")
            ));
        }
        for (c, claim) in m.claims.iter().enumerate() {
            s.push_str(&format!("claim {c} proof={}\n", claim.proof));
            for x in &claim.mutants {
                s.push_str(&format!(
                    "mutant defined={} exact={} def={} private={}\n",
                    u8::from(x.defined),
                    u8::from(x.exact),
                    x.def,
                    x.private
                ));
            }
        }
        for e in &self.edits {
            s.push_str(&format!(
                "edit {}\n",
                match e {
                    Edit::Body(i) => format!("body {i}"),
                    Edit::Move(i, f) => format!("move {i} {f}"),
                    Edit::MutantDef(c, j) => format!("mdef {c} {j}"),
                    Edit::Private(c, j) => format!("private {c} {j}"),
                    Edit::Toggle(c, j) => format!("toggle {c} {j}"),
                    Edit::Proof(c) => format!("proof {c}"),
                    Edit::Extra => "extra".to_string(),
                    Edit::Toolchain => "toolchain".to_string(),
                }
            ));
        }
        s
    }

    fn parse(text: &str) -> Result<Self, String> {
        let mut model = Model {
            files: 1,
            decls: Vec::new(),
            claims: Vec::new(),
            extra: 0,
            toolchain: 0,
        };
        let mut edits = Vec::new();
        let num = |w: Option<&&str>| -> Result<usize, String> {
            w.and_then(|w| w.parse().ok())
                .ok_or_else(|| "a number".to_string())
        };
        let key = |w: &str, k: &str| -> Result<u8, String> {
            w.strip_prefix(k)
                .and_then(|v| v.strip_prefix('='))
                .and_then(|v| v.parse().ok())
                .ok_or_else(|| format!("{k}=<number> in {w}"))
        };
        for line in text.lines() {
            let w: Vec<&str> = line.split_whitespace().collect();
            let byte =
                |i: usize| num(w.get(i)).and_then(|n| u8::try_from(n).map_err(|e| e.to_string()));
            match w.first().copied() {
                Some("files") => model.files = byte(1)?,
                Some("extra") if w.len() > 1 => model.extra = byte(1)?,
                Some("toolchain") if w.len() > 1 => model.toolchain = byte(1)?,
                Some("decl") => {
                    let calls = w
                        .get(4)
                        .and_then(|c| c.strip_prefix("calls="))
                        .ok_or("calls=")?
                        .split(',')
                        .filter(|c| !c.is_empty())
                        .map(|c| c.parse::<u8>().map_err(|e| e.to_string()))
                        .collect::<Result<_, _>>()?;
                    model.decls.push(Decl {
                        file: key(w.get(2).unwrap_or(&""), "file")?,
                        tag: key(w.get(3).unwrap_or(&""), "tag")?,
                        calls,
                    });
                }
                Some("claim") => model.claims.push(Claim {
                    proof: key(w.get(2).unwrap_or(&""), "proof")?,
                    mutants: Vec::new(),
                }),
                Some("mutant") => {
                    let m = Mutant {
                        defined: key(w.get(1).unwrap_or(&""), "defined")? != 0,
                        exact: key(w.get(2).unwrap_or(&""), "exact")? != 0,
                        def: key(w.get(3).unwrap_or(&""), "def")?,
                        private: key(w.get(4).unwrap_or(&""), "private")?,
                    };
                    model
                        .claims
                        .last_mut()
                        .ok_or("mutant before claim")?
                        .mutants
                        .push(m);
                }
                Some("edit") => edits.push(match w.get(1).copied() {
                    Some("body") => Edit::Body(num(w.get(2))?),
                    Some("move") => Edit::Move(
                        num(w.get(2))?,
                        u8::try_from(num(w.get(3))?).map_err(|e| e.to_string())?,
                    ),
                    Some("mdef") => Edit::MutantDef(num(w.get(2))?, num(w.get(3))?),
                    Some("private") => Edit::Private(num(w.get(2))?, num(w.get(3))?),
                    Some("toggle") => Edit::Toggle(num(w.get(2))?, num(w.get(3))?),
                    Some("proof") => Edit::Proof(num(w.get(2))?),
                    Some("extra") => Edit::Extra,
                    Some("toolchain") => Edit::Toolchain,
                    _ => return Err(format!("not an edit: {line}")),
                }),
                _ => return Err(format!("not a line of a scenario: {line}")),
            }
        }
        Ok(Self { model, edits })
    }
}

fn edit_strategy() -> BoxedStrategy<Edit> {
    prop_oneof![
        4 => (0_usize..8).prop_map(Edit::Body),
        1 => (0_usize..8, 0_u8..3).prop_map(|(i, f)| Edit::Move(i, f)),
        2 => (0_usize..3, 0_usize..2).prop_map(|(c, j)| Edit::MutantDef(c, j)),
        2 => (0_usize..3, 0_usize..2).prop_map(|(c, j)| Edit::Private(c, j)),
        1 => (0_usize..3, 0_usize..2).prop_map(|(c, j)| Edit::Toggle(c, j)),
        1 => (0_usize..3).prop_map(Edit::Proof),
        1 => Just(Edit::Extra),
        1 => Just(Edit::Toolchain),
    ]
    .boxed()
}

fn model_strategy() -> BoxedStrategy<Model> {
    let decl = (0_u8..3, 0_u8..3, vec(0_u8..4, 0..3)).prop_map(|(file, tag, calls)| Decl {
        file,
        tag,
        calls,
    });
    let mutant = (
        proptest::bool::weighted(0.8),
        any::<bool>(),
        0_u8..3,
        0_u8..3,
    )
        .prop_map(|(defined, exact, def, private)| Mutant {
            defined,
            exact,
            def,
            private,
        });
    let claim = (0_u8..3, vec(mutant, 1..=2)).prop_map(|(proof, mutants)| Claim { proof, mutants });
    (
        1_u8..=3,
        vec(decl, 4..=7),
        vec(claim, 1..=3),
        0_u8..3,
        0_u8..3,
    )
        .prop_map(|(files, decls, claims, extra, toolchain)| Model {
            files,
            decls,
            claims,
            extra,
            toolchain,
        })
        .boxed()
}

/// The stand-in gate: reports every stage and theorem as passing, then one
/// result per selected mutant from `kills.json`. The kill table is the
/// stand-in for Lean and lives outside `proofs/`, whose files are gate inputs
/// (#91); the gate reports one fixed tool identity, without which nothing is
/// reused.
const GATE: &str = r#"import json, sys, tomllib
c = tomllib.load(open("proofs/claims.toml", "rb"))
table = json.load(open("kills.json"))
def e(**f): print("TAUTEN-PROOFS " + json.dumps(f), flush=True)
e(tool="gate-image", identity="sha256:trial")
for s in ("tools", "extract", "drift", "build"): e(stage=s, status="ok")
seen = set()
for k in c["claim"]:
    for t in k["theorems"]:
        if t in seen: continue
        seen.add(t)
        e(theorem=t, status="ok")
        e(theorem=t, premises=[])
e(stage="audit", status="ok")
owner = [m for k in c["claim"] for m in k["mutants"]]
chosen = [m for m in sys.argv[2].split(",") if m] if len(sys.argv) > 2 and sys.argv[1] == "only" else owner
for m in chosen:
    r = table[m]
    e(mutant=m, status=r["status"], broken=r["broken"], direct=r["direct"])
e(stage="mutants", status="ok")
"#;

/// One line per claim and per mutant of a record: what a ship run and a
/// full run must agree on.
const PROJECT: &str = r#"import json, sys
v = json.load(open(sys.argv[1]))
for c in sorted(v["claims"], key=lambda c: (c["file"], c["function"])):
    print("claim", c["function"], c["file"], c["outcome"], c["badge"], ",".join(c.get("assumes") or []), ",".join(c["theorems"]))
    for m in sorted(c.get("mutant_results") or [], key=lambda m: m["mutant"]):
        print("  mutant", m["mutant"], m["status"], ",".join(sorted(m.get("broken") or [])), "|", ",".join(sorted(m.get("direct") or [])))
"#;

/// The variables the tool under test needs besides the case environment:
/// where to find `cargo`, `rustup` and `python3`.
#[must_use]
pub fn tool_env() -> Vec<(String, String)> {
    let home = std::env::var("HOME").unwrap_or_default();
    let var = |k: &str, default: String| std::env::var(k).unwrap_or(default);
    let mut vars = vec![
        ("PATH".to_string(), var("PATH", String::new())),
        (
            "CARGO_HOME".to_string(),
            var("CARGO_HOME", format!("{home}/.cargo")),
        ),
        (
            "RUSTUP_HOME".to_string(),
            var("RUSTUP_HOME", format!("{home}/.rustup")),
        ),
    ];
    vars.extend(
        std::env::var("RUSTUP_TOOLCHAIN")
            .ok()
            .map(|t| ("RUSTUP_TOOLCHAIN".to_string(), t)),
    );
    vars
}

/// A `cargo-tauten` binary as a target; `plant` is the variable that
/// switches a planted defect of the trial's copy.
#[must_use]
pub fn target(name: &str, program: &Path, plant: Option<Planted>) -> Target {
    let mut env = tool_env();
    env.extend(plant.map(|p| {
        let (k, v) = p.switch();
        (k.to_string(), v.to_string())
    }));
    Target {
        name: name.to_string(),
        program: program.to_path_buf(),
        env,
    }
}

/// The required set: the shipped planner must agree with a full run; the
/// trial's copy of it, with a historical defect planted, must not.
#[must_use]
pub fn controls(shipped: &Path, planted: &Path) -> Vec<ControlSpec> {
    let spec = |id, name: &str, program: &Path, plant, expect| ControlSpec {
        id,
        name: name.to_string(),
        target: target(name, program, plant),
        expect,
    };
    vec![
        spec(0, "shipped", shipped, None, Expect::Pass),
        spec(
            1,
            "pre-79-per-file-closure",
            planted,
            Some(Planted::PerFileClosure),
            Expect::Fail,
        ),
        spec(
            2,
            "pre-80-empty-fingerprint",
            planted,
            Some(Planted::EmptyMutantFingerprint),
            Expect::Fail,
        ),
    ]
}

/// The adapter for `cargo tauten proofs`.
#[derive(Debug, Clone, Copy, Default)]
pub struct ShipAdapter;

struct Ctx<'a> {
    target: &'a Target,
    vars: Vec<(String, String)>,
    root: PathBuf,
    limits: &'a Limits,
}

impl Ctx<'_> {
    fn exec(&self, program: &Path, args: &[String]) -> Ran {
        run(
            &Invocation {
                program,
                args,
                stdin: &[],
                env: &self.vars,
                cwd: &self.root,
            },
            self.limits,
        )
    }

    /// `cargo tauten proofs <extra>` on the live tree; the exit code, or the
    /// infrastructure result.
    fn proofs(&self, extra: &[&str]) -> Result<Option<i32>, Case> {
        let mut args: Vec<String> = ["tauten", "proofs"]
            .iter()
            .map(|s| (*s).to_string())
            .collect();
        args.extend(extra.iter().map(|s| (*s).to_string()));
        args.push("--live".to_string());
        args.push("--manifest-path".to_string());
        args.push(self.root.join("Cargo.toml").display().to_string());
        match self.exec(&self.target.program, &args) {
            Ran::Done { status, .. } => Ok(status),
            Ran::Timeout => Err(Case::Timeout),
            Ran::ToolMissing => Err(Case::ToolMissing),
            Ran::OutputLimit | Ran::Failed(_) => Err(Case::Broken),
        }
    }

    fn record_path(&self) -> PathBuf {
        self.root.join("proofs/claims.json")
    }

    /// The comparable projection of the current record.
    fn project(&self) -> Result<String, Case> {
        let script = self.root.join("project.py");
        if fs::write(&script, PROJECT).is_err() {
            return Err(Case::Broken);
        }
        let args = vec![
            script.display().to_string(),
            self.record_path().display().to_string(),
        ];
        match self.exec(Path::new("python3"), &args) {
            Ran::Done {
                status: Some(0),
                stdout,
                ..
            } => Ok(String::from_utf8_lossy(&stdout).into_owned()),
            Ran::ToolMissing => Err(Case::ToolMissing),
            Ran::Timeout => Err(Case::Timeout),
            Ran::Done { .. } | Ran::OutputLimit | Ran::Failed(_) => Err(Case::Broken),
        }
    }
}

fn copy_dir(from: &Path, to: &Path) -> std::io::Result<()> {
    fs::create_dir_all(to)?;
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        let name = entry.file_name();
        if name == "target" || name == ".lake" {
            continue;
        }
        if entry.file_type()?.is_dir() {
            copy_dir(&entry.path(), &to.join(&name))?;
        } else {
            fs::copy(entry.path(), to.join(&name))?;
        }
    }
    Ok(())
}

fn write_files(root: &Path, files: &BTreeMap<String, String>) -> std::io::Result<()> {
    for (rel, text) in files {
        let path = root.join(rel);
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir)?;
        }
        fs::write(path, text)?;
    }
    Ok(())
}

impl Adapter for ShipAdapter {
    type Input = Scenario;

    fn name(&self) -> String {
        format!(
            "ship-adapter-1 gate={} project={}",
            digest(GATE.as_bytes()),
            digest(PROJECT.as_bytes())
        )
    }

    fn strategy(&self) -> BoxedStrategy<Scenario> {
        (model_strategy(), vec(edit_strategy(), 1..=4))
            .prop_map(|(model, edits)| Scenario { model, edits })
            .boxed()
    }

    fn encode(&self, input: &Scenario) -> String {
        input.text()
    }

    fn decode(&self, text: &str) -> Result<Scenario, String> {
        Scenario::parse(text)
    }

    fn valid(&self, input: &Scenario) -> bool {
        input.well_formed()
    }

    fn setup(&self, env: &Env, input: &Scenario) -> Result<(), String> {
        let root = env.work.join("p");
        copy_dir(&fixture_dir(), &root).map_err(|e| e.to_string())?;
        for gone in [
            "proofs/Extracted/SubKernel.lean",
            "proofs/Proofs/SubKernel.lean",
            "proofs/claims.json",
        ] {
            fs::remove_file(root.join(gone)).map_err(|e| e.to_string())?;
        }
        write_files(&root, &input.model.render()).map_err(|e| e.to_string())?;
        fs::write(root.join("fake_gate.py"), GATE).map_err(|e| e.to_string())
    }

    fn execute(
        &self,
        target: &Target,
        env: &Env,
        input: &Scenario,
        limits: &Limits,
        trace: &mut Vec<String>,
    ) -> Case {
        let mut vars = env.vars();
        vars.extend(target.env.iter().cloned());
        let ctx = Ctx {
            target,
            vars,
            root: env.work.join("p"),
            limits,
        };
        let first = ctx.proofs(&[]);
        let started = match (first, ctx.project()) {
            (Ok(_), Ok(_)) => Ok(()),
            (Err(c), _) | (_, Err(c)) => Err(c),
        };
        if let Err(c) = started {
            trace.push("recording the first full run failed".to_string());
            return c;
        }
        for (k, edit) in input.edits.iter().enumerate() {
            let model = input.after(k.saturating_add(1));
            if write_files(&ctx.root, &model.render()).is_err() {
                return Case::Broken;
            }
            let Ok(start) = fs::read(ctx.record_path()) else {
                return Case::Broken;
            };
            let (ship_exit, shipped) = match (ctx.proofs(&["--level", "ship"]), ctx.project()) {
                (Ok(e), Ok(p)) => (e, p),
                (Err(c), _) | (_, Err(c)) => return c,
            };
            let Ok(ship_record) = fs::read(ctx.record_path()) else {
                return Case::Broken;
            };
            if fs::write(ctx.record_path(), &start).is_err() {
                return Case::Broken;
            }
            let (full_exit, full) = match (ctx.proofs(&[]), ctx.project()) {
                (Ok(e), Ok(p)) => (e, p),
                (Err(c), _) | (_, Err(c)) => return c,
            };
            trace.push(format!(
                "edit {} {edit:?}: ship exit {ship_exit:?}, full exit {full_exit:?}",
                k.saturating_add(1)
            ));
            if ship_exit != full_exit || shipped != full {
                for line in shipped.lines().filter(|l| !full.lines().any(|f| f == *l)) {
                    trace.push(format!("ship only: {line}"));
                }
                for line in full.lines().filter(|l| !shipped.lines().any(|s| s == *l)) {
                    trace.push(format!("full only: {line}"));
                }
                return Case::Fail(PROP_AGREE);
            }
            // The next step starts from the ship run's own record.
            if fs::write(ctx.record_path(), ship_record).is_err() {
                return Case::Broken;
            }
        }
        Case::Pass
    }
}
