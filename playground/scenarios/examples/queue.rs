//! Run the queue example by hand: `cargo build --bins && cargo run --example queue`.
//! Prints one result line per property. Runs on the host: a temporary
//! directory is not isolation, and the tool under test is trusted code.

use std::path::PathBuf;
use std::time::Duration;
use tauten_scenarios::engine::{Settings, evaluate};
use tauten_scenarios::proc::Limits;
use tauten_scenarios::queue::{PROP_FIFO, PROP_FIFO_NAME, QueueAdapter, controls};

fn main() {
    let exe = std::env::current_exe().unwrap_or_default();
    let program: PathBuf = exe
        .parent()
        .and_then(std::path::Path::parent)
        .map(|dir| dir.join("queue"))
        .unwrap_or_default();
    let settings = Settings {
        cases: 100,
        max_rejects: 1000,
        shrink_steps: 500,
        seed: 7,
        limits: Limits {
            deadline: Duration::from_secs(10),
            output: 64 * 1024,
        },
        base: std::env::temp_dir().join("tauten-scenarios-example"),
    };
    let report = evaluate(
        &QueueAdapter,
        PROP_FIFO,
        PROP_FIFO_NAME,
        &controls(&program),
        &settings,
    );
    println!("{}", report.line());
    let _cleaned = std::fs::remove_dir_all(&settings.base);
}
