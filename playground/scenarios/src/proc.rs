//! One command with a deadline and an output limit.
//!
//! The command runs in its own process group with an explicit environment
//! and argv array (never a shell string). On a deadline or an output
//! overflow the group is killed and the leader reaped. A descendant that
//! leaves the group is outside the guarantee (the process-group assumption
//! of #26). The result is a fact for the runner to read, never a verdict.

use rustix::process::{Pid, Signal, kill_process_group};
use std::io::{Read, Write};
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

/// How long and how much one command may take.
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    /// Wall-clock deadline for the command.
    pub deadline: Duration,
    /// Bytes of stdout and of stderr kept; more is an overflow.
    pub output: usize,
}

/// What one command did.
#[derive(Debug)]
pub enum Ran {
    /// It exited (`status` is `None` when a signal ended it).
    Done {
        /// Exit code.
        status: Option<i32>,
        /// Captured stdout.
        stdout: Vec<u8>,
        /// Captured stderr.
        stderr: Vec<u8>,
    },
    /// The deadline passed; the group was killed.
    Timeout,
    /// The program does not exist.
    ToolMissing,
    /// More output than the limit; the group was killed.
    OutputLimit,
    /// The command could not be run for another reason.
    Failed(String),
}

/// One command to run.
#[derive(Debug)]
pub struct Invocation<'a> {
    /// The program, as a path.
    pub program: &'a Path,
    /// Its argv, without the program.
    pub args: &'a [String],
    /// Bytes written to its stdin.
    pub stdin: &'a [u8],
    /// Its whole environment.
    pub env: &'a [(String, String)],
    /// Its working directory.
    pub cwd: &'a Path,
}

fn read_capped<R: Read>(mut reader: R, cap: usize, over: &AtomicBool) -> Vec<u8> {
    let mut kept = Vec::new();
    let mut chunk = [0_u8; 4096];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) | Err(_) => return kept,
            Ok(n) => {
                let part = chunk.get(..n).unwrap_or(&[]);
                if kept.len().saturating_add(n) > cap {
                    over.store(true, Ordering::SeqCst);
                    return kept;
                }
                kept.extend_from_slice(part);
            }
        }
    }
}

fn kill_group(pid: u32) {
    if let Some(pid) = i32::try_from(pid).ok().and_then(Pid::from_raw) {
        // The group may already be gone: nothing to do then.
        let _gone = kill_process_group(pid, Signal::KILL);
    }
}

/// Run `inv` under `limits`.
#[must_use]
pub fn run(inv: &Invocation<'_>, limits: &Limits) -> Ran {
    if !inv.cwd.is_dir() {
        return Ran::Failed(format!(
            "working directory {} is missing",
            inv.cwd.display()
        ));
    }
    let mut cmd = Command::new(inv.program);
    cmd.args(inv.args)
        .current_dir(inv.cwd)
        .env_clear()
        .envs(inv.env.iter().map(|(k, v)| (k.as_str(), v.as_str())))
        .process_group(0)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = match cmd.spawn() {
        Ok(child) => child,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ran::ToolMissing,
        Err(e) => return Ran::Failed(e.to_string()),
    };
    let over = Arc::new(AtomicBool::new(false));
    let feeder = child.stdin.take().map(|mut stdin| {
        let bytes = inv.stdin.to_vec();
        thread::spawn(move || {
            // The command may exit without reading its input.
            let _unread = stdin.write_all(&bytes);
        })
    });
    let out = child.stdout.take().map(|r| {
        let (cap, over) = (limits.output, Arc::clone(&over));
        thread::spawn(move || read_capped(r, cap, &over))
    });
    let err = child.stderr.take().map(|r| {
        let (cap, over) = (limits.output, Arc::clone(&over));
        thread::spawn(move || read_capped(r, cap, &over))
    });
    let started = Instant::now();
    let pid = child.id();
    let mut timed_out = false;
    let mut status = None;
    loop {
        if over.load(Ordering::SeqCst) {
            break;
        }
        match child.try_wait() {
            Ok(Some(s)) => {
                status = Some(s.code());
                break;
            }
            Ok(None) => {}
            Err(e) => {
                kill_group(pid);
                let _reaped = child.wait();
                return Ran::Failed(e.to_string());
            }
        }
        if started.elapsed() >= limits.deadline {
            timed_out = true;
            break;
        }
        thread::sleep(Duration::from_millis(1));
    }
    // Always clean the group up, also after a normal exit: no stray
    // descendant outlives its case.
    kill_group(pid);
    let _reaped = child.wait();
    if let Some(feeder) = feeder {
        let _joined = feeder.join();
    }
    let stdout = out.and_then(|h| h.join().ok()).unwrap_or_default();
    let stderr = err.and_then(|h| h.join().ok()).unwrap_or_default();
    if over.load(Ordering::SeqCst) {
        Ran::OutputLimit
    } else if timed_out {
        Ran::Timeout
    } else if let Some(status) = status {
        Ran::Done {
            status,
            stdout,
            stderr,
        }
    } else {
        Ran::Failed("the command was not waited for".to_string())
    }
}
