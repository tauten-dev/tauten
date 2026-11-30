//! The example executable under test: a persistent FIFO queue.
//!
//! State lives in `queue.state` in the working directory, one integer per
//! line, so it persists between invocations of one scenario. The mode comes
//! from `QUEUE_MODE`:
//! - unset or `fifo`: correct.
//! - `lifo`: the planted defect, `pop` takes the newest item.
//! - `noop`: `push` and `pop` change nothing (the no-op control).
//! - `hang`: never answers (exercises the deadline).
//! - `flood`: prints without end (exercises the output limit).
//!
//! Commands: `push <n>`, `pop` (prints the item or `empty`), `len`.

use std::fs;
use std::io::Write;
use std::process::ExitCode;

const STATE: &str = "queue.state";

fn load() -> Vec<i64> {
    fs::read_to_string(STATE)
        .map(|text| text.lines().filter_map(|l| l.trim().parse().ok()).collect())
        .unwrap_or_default()
}

fn store(items: &[i64]) -> std::io::Result<()> {
    let mut text = String::new();
    for item in items {
        text.push_str(&item.to_string());
        text.push('\n');
    }
    fs::write(STATE, text)
}

fn run(args: &[String], mode: &str) -> Result<String, String> {
    match mode {
        "hang" => loop {
            std::thread::sleep(std::time::Duration::from_secs(60));
        },
        "flood" => {
            let line = "x".repeat(1024);
            let out = std::io::stdout();
            let mut out = out.lock();
            loop {
                if writeln!(out, "{line}").is_err() {
                    return Err("closed".to_string());
                }
            }
        }
        _ => {}
    }
    let noop = mode == "noop";
    let lifo = mode == "lifo";
    let mut items = load();
    match args.first().map(String::as_str) {
        Some("push") => {
            let n = args
                .get(1)
                .and_then(|s| s.parse::<i64>().ok())
                .ok_or_else(|| "usage: push <n>".to_string())?;
            if !noop {
                items.push(n);
                store(&items).map_err(|e| e.to_string())?;
            }
            Ok(String::new())
        }
        Some("pop") => {
            if noop || items.is_empty() {
                return Ok("empty".to_string());
            }
            let taken = if lifo {
                items.pop()
            } else {
                Some(items.remove(0))
            };
            store(&items).map_err(|e| e.to_string())?;
            Ok(taken.map_or_else(|| "empty".to_string(), |n| n.to_string()))
        }
        Some("len") => Ok(items.len().to_string()),
        _ => Err("usage: queue push <n> | pop | len".to_string()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mode = std::env::var("QUEUE_MODE").unwrap_or_default();
    match run(&args, &mode) {
        Ok(out) => {
            if !out.is_empty() {
                println!("{out}");
            }
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("{message}");
            ExitCode::from(2)
        }
    }
}
