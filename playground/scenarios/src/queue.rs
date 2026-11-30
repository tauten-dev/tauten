//! The queue example: an adapter for `src/bin/queue.rs`.
//!
//! The law: the executable behaves as a list model. After any sequence of
//! `push`, `pop` and `len`, every `pop` returns the model's front (or
//! `empty`) and every `len` its length. The oracle is the model: a `Vec`
//! with `push`, remove-front and `len`, written independently of the
//! executable.

use crate::engine::{Adapter, ControlSpec, Target};
use crate::env::Env;
use crate::proc::{Invocation, Limits, Ran, run};
use proptest::collection::vec;
use proptest::prelude::{Just, Strategy, prop_oneof};
use proptest::strategy::BoxedStrategy;
use std::path::Path;
use tauten_check_kernel::campaign::Case;
use tauten_check_kernel::control::Expect;

/// The one property of the example.
pub const PROP_FIFO: usize = 0;
/// Its name in result lines.
pub const PROP_FIFO_NAME: &str = "fifo-model";

/// One operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Op {
    /// `queue push <n>`.
    Push(i64),
    /// `queue pop`.
    Pop,
    /// `queue len`.
    Len,
}

impl Op {
    fn argv(&self) -> Vec<String> {
        match self {
            Self::Push(n) => vec!["push".to_string(), n.to_string()],
            Self::Pop => vec!["pop".to_string()],
            Self::Len => vec!["len".to_string()],
        }
    }

    fn text(&self) -> String {
        self.argv().join(" ")
    }
}

/// The independent oracle: a list model.
#[derive(Debug, Default)]
pub struct Model {
    items: Vec<i64>,
}

impl Model {
    /// What the executable must print for `op`, advancing the model.
    pub fn expect(&mut self, op: &Op) -> String {
        match op {
            Op::Push(n) => {
                self.items.push(*n);
                String::new()
            }
            Op::Pop => {
                if self.items.is_empty() {
                    "empty".to_string()
                } else {
                    self.items.remove(0).to_string()
                }
            }
            Op::Len => self.items.len().to_string(),
        }
    }
}

/// The adapter for the queue executable.
#[derive(Debug, Clone, Copy, Default)]
pub struct QueueAdapter;

impl Adapter for QueueAdapter {
    type Input = Vec<Op>;

    fn name(&self) -> String {
        "queue-adapter-1 model=list".to_string()
    }

    fn strategy(&self) -> BoxedStrategy<Vec<Op>> {
        let op = prop_oneof![
            (-3_i64..=3).prop_map(Op::Push),
            Just(Op::Pop),
            Just(Op::Len),
        ];
        vec(op, 0..24).boxed()
    }

    fn encode(&self, ops: &Vec<Op>) -> String {
        ops.iter().map(Op::text).collect::<Vec<_>>().join("\n")
    }

    fn decode(&self, text: &str) -> Result<Vec<Op>, String> {
        text.lines()
            .map(|line| {
                let words: Vec<&str> = line.split_whitespace().collect();
                match words.as_slice() {
                    ["push", n] => n.parse().map(Op::Push).map_err(|e| format!("{line}: {e}")),
                    ["pop"] => Ok(Op::Pop),
                    ["len"] => Ok(Op::Len),
                    _ => Err(format!("not an operation: {line}")),
                }
            })
            .collect()
    }

    /// An empty sequence says nothing: it is rejected.
    fn valid(&self, ops: &Vec<Op>) -> bool {
        !ops.is_empty()
    }

    fn execute(
        &self,
        target: &Target,
        env: &Env,
        ops: &Vec<Op>,
        limits: &Limits,
        trace: &mut Vec<String>,
    ) -> Case {
        let mut vars = env.vars();
        vars.extend(target.env.iter().cloned());
        let mut model = Model::default();
        for op in ops {
            let args = op.argv();
            let inv = Invocation {
                program: &target.program,
                args: &args,
                stdin: &[],
                env: &vars,
                cwd: &env.work,
            };
            let want = model.expect(op);
            match run(&inv, limits) {
                Ran::Timeout => {
                    trace.push(format!("{}: deadline", op.text()));
                    return Case::Timeout;
                }
                Ran::ToolMissing => {
                    trace.push(format!("{}: tool missing", op.text()));
                    return Case::ToolMissing;
                }
                Ran::OutputLimit => {
                    trace.push(format!("{}: output limit", op.text()));
                    return Case::Broken;
                }
                Ran::Failed(m) => {
                    trace.push(format!("{}: {m}", op.text()));
                    return Case::Broken;
                }
                Ran::Done { status, stdout, .. } => {
                    let got = String::from_utf8_lossy(&stdout).trim().to_string();
                    trace.push(format!(
                        "{} -> exit {status:?} {got:?} (model {want:?})",
                        op.text()
                    ));
                    if status != Some(0) || got != want {
                        return Case::Fail(PROP_FIFO);
                    }
                }
            }
        }
        Case::Pass
    }
}

/// The required set of the queue's property: the correct executable must
/// pass, the planted FIFO defect and the no-op must fail it.
#[must_use]
pub fn controls(program: &Path) -> Vec<ControlSpec> {
    let target = |name: &str, mode: &str| Target {
        name: name.to_string(),
        program: program.to_path_buf(),
        env: vec![("QUEUE_MODE".to_string(), mode.to_string())],
    };
    vec![
        ControlSpec {
            id: 0,
            name: "correct".to_string(),
            target: target("queue", "fifo"),
            expect: Expect::Pass,
        },
        ControlSpec {
            id: 1,
            name: "lifo-defect".to_string(),
            target: target("queue-lifo", "lifo"),
            expect: Expect::Fail,
        },
        ControlSpec {
            id: 2,
            name: "noop".to_string(),
            target: target("queue-noop", "noop"),
            expect: Expect::Fail,
        },
    ]
}
