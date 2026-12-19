//! Serialize cooperating invocations across projects, not just worktrees.
use std::env;
use std::fs::{File, OpenOptions, TryLockError};
use std::io::{Read, Seek, Write};
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::PathBuf;
use std::process::{Command, ExitCode};
use std::time::Duration;

use anyhow::{Context, Result, bail};

use super::{Run, probe};

fn acquire(uid: u32, no_wait: bool) -> Result<File> {
    let dir = env::var_os("XDG_RUNTIME_DIR").map_or_else(|| PathBuf::from("/tmp"), PathBuf::from);
    let path = dir.join(format!("tauten-heavy-{uid}.lock"));
    let mut file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .mode(0o600)
        .open(&path)
        .with_context(|| format!("opening {}", path.display()))?;
    let meta = file.metadata()?;
    if !meta.is_file() || meta.uid() != uid || meta.nlink() != 1 || path.is_symlink() {
        bail!("unsafe lock file {}", path.display());
    }
    match file.try_lock() {
        Ok(()) => (),
        Err(TryLockError::WouldBlock) => {
            let mut holder = String::new();
            Read::by_ref(&mut file)
                .take(256)
                .read_to_string(&mut holder)?;
            eprintln!(
                "tauten: heavy job lock {} held by {}",
                path.display(),
                holder.trim()
            );
            if no_wait {
                bail!("--no-wait: another job holds the lock");
            }
            eprintln!("tauten: waiting for the heavy job lock");
            file.lock()?;
        }
        Err(TryLockError::Error(err)) => return Err(err.into()),
    }
    file.rewind()?;
    file.set_len(0)?;
    writeln!(file, "tools run pid {}", std::process::id())?;
    Ok(file)
}

fn wait_for_load(cores: usize, no_wait: bool) -> Result<()> {
    loop {
        let line = probe("uptime", &[]).context("cannot check uptime")?;
        eprintln!("tauten: {line}");
        let load: f64 = line
            .split_once("load average:")
            .and_then(|(_, rest)| rest.split(',').next())
            .context("no load average from uptime")?
            .trim()
            .parse()?;
        if !load.is_finite() || load < 0.0 {
            bail!("invalid load average");
        }
        if load * 2.0 <= cores as f64 {
            return Ok(());
        }
        if no_wait {
            bail!("--no-wait: host load exceeds half the CPU count");
        }
        eprintln!("tauten: host load high; waiting ten minutes");
        std::thread::sleep(Duration::from_secs(600));
    }
}

fn image(metadata: &serde_json::Value, lite: bool) -> Result<String> {
    let key = if lite { "image-lite" } else { "image" };
    let suffix = if lite { "-lite" } else { "" };
    let name = match metadata.get("tauten").and_then(|t| t.get(key)) {
        Some(v) => v
            .as_str()
            .with_context(|| format!("{key} must be a string"))?
            .to_owned(),
        None => format!(
            "ghcr.io/tauten-dev/tauten:{}{suffix}",
            env!("CARGO_PKG_VERSION")
        ),
    };
    if name.is_empty() || name.starts_with('-') || name.contains(char::is_whitespace) {
        bail!("invalid {key} reference");
    }
    if let Some((_, digest)) = name.split_once('@') {
        if !digest
            .strip_prefix("sha256:")
            .is_some_and(|d| d.len() == 64 && d.bytes().all(|c| c.is_ascii_hexdigit()))
        {
            bail!("invalid sha256 digest for {key}");
        }
    } else {
        eprintln!("tauten: warning: {name} has no digest; a registry tag can move");
    }
    Ok(name)
}

pub(super) fn launch(args: Run) -> Result<ExitCode> {
    let uid = probe("id", &["-u"]).context("no user ID")?.parse::<u32>()?;
    let gid = probe("id", &["-g"])
        .context("no group ID")?
        .parse::<u32>()?;
    let _lock = acquire(uid, args.no_wait)?;
    let cores = probe("nproc", &[])
        .context("cannot determine host CPUs")?
        .parse::<usize>()?;
    let cap = (cores / 4).max(1);
    let cpus = match args.cpus {
        Some(n) => n.get(),
        None => match env::var("TAUTEN_CPUS") {
            Ok(n) => n
                .parse::<std::num::NonZeroUsize>()
                .context("invalid TAUTEN_CPUS")?
                .get(),
            Err(_) => cap,
        },
    }
    .min(cap);
    let memory = &args.memory;
    if memory.is_empty() || memory.starts_with(['-', '0']) {
        bail!("a positive Docker memory limit is required");
    }
    let workspace = cargo_metadata::MetadataCommand::new().no_deps().exec()?;
    if workspace.workspace_root.as_str().contains(':') {
        bail!("cannot mount a workspace path containing ':'");
    }
    let image = image(&workspace.workspace_metadata, args.lite)?;
    wait_for_load(cores, args.no_wait)?;
    eprintln!("tauten: {image}: {cpus} CPU(s), {memory}, nice 19, idle I/O");
    let mut docker = Command::new("nice");
    docker
        .args([
            "-n",
            "19",
            "ionice",
            "-c3",
            "docker",
            "run",
            "--rm",
            "--init",
            "--cpu-shares=512",
            "--pids-limit=1024",
        ])
        .arg(format!("--cpus={cpus}"))
        .arg(format!("--memory={memory}"))
        .arg(format!("--memory-swap={memory}"))
        .arg(format!("--user={uid}:{gid}"))
        .arg("--volume")
        .arg(format!("{}:/workspace:ro", workspace.workspace_root))
        .arg("--workdir=/workspace")
        .args([
            "-e",
            "HOME=/tmp",
            "-e",
            "CARGO_HOME=/tmp/cargo",
            "-e",
            "CARGO_TARGET_DIR=/tmp/target",
        ]);
    for key in [
        "TAUTEN_CPUS",
        "TAUTEN_PROOFS_CPUS",
        "TAUTEN_MUTANT_JOBS",
        "CARGO_BUILD_JOBS",
        "RUST_TEST_THREADS",
    ] {
        docker.arg("-e").arg(format!("{key}={cpus}"));
    }
    if args.offline {
        docker.args(["--network=none", "--pull=never"]);
    }
    let status = docker
        .arg("--entrypoint=nice")
        .arg(&image)
        .args(["-n", "19", "ionice", "-c3", "--"])
        .args(args.command)
        .status()
        .with_context(|| format!("starting Docker for {image}"))?;
    match status.code().and_then(|code| u8::try_from(code).ok()) {
        Some(125 | 126 | 127) | None => {
            bail!("Docker or image {image} unavailable, or command could not start: {status}")
        }
        Some(code) => Ok(ExitCode::from(code)),
    }
}
