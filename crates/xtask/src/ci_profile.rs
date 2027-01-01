//! What tauten's own Buildbot CI runs (`.ci/pilot.json`, #343).
//!
//! That CI runs the gates the committed profile lists and passes a commit when all of them
//! pass. So a gate that is missing from the profile, or that runs another command, would
//! pass without the work. This check compares the profile with the gates below. The
//! `workspace` gate and the `package` gate both run it. The CI's side also pins the four ids
//! and commands, which no commit here can change.
//!
//! The commands name services of `compose.yaml` and `docker/ci.yaml`. An entrypoint, an image, a
//! mount or a variable there decides what a gate does as much as its command, so both files are
//! compared whole. Changing one of them means changing it here too.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use serde_json::{Value, json};

const GATE_IDS: [&str; 4] = ["workspace", "proofs", "referee", "package"];

fn read(root: &Path, path: &str) -> Result<String, String> {
    fs::read_to_string(root.join(path)).map_err(|e| format!("failed to read {path}: {e}"))
}

/// The command of a gate that runs in a service of `compose.yaml`.
fn in_container(service: &str, command: &[&str]) -> Vec<String> {
    "docker compose -f compose.yaml -f docker/ci.yaml run --rm"
        .split(' ')
        .chain([service])
        .chain(command.iter().copied())
        .map(String::from)
        .collect()
}

fn expected_argv(gate: &str, toolchain: &str) -> Vec<String> {
    let nightly = format!("+{toolchain}");
    let xtask = |task| ["cargo", &nightly, "run", "-p", "xtask", "--", task];
    match gate {
        "workspace" => in_container("gate", &xtask("gate")),
        "proofs" => in_container("proofs", &["bash", "proofs/gate.sh"]),
        "package" => in_container("dev", &xtask("package")),
        _ => vec!["bash".into(), "tools/alloy-referee/gate.sh".into()],
    }
}

/// Compares a profile with the gates above, for this workspace version and toolchain.
fn check_profile(profile: &Value, version: &str, toolchain: &str) -> Result<(), String> {
    if profile["project"] != "tauten" {
        return Err(format!("project is {}, not \"tauten\"", profile["project"]));
    }
    if profile["version"] != version {
        return Err(format!(
            "version is {}, the workspace version in Cargo.toml is \"{version}\"",
            profile["version"]
        ));
    }
    let gates = profile["gates"].as_array().ok_or("gates is not a list")?;
    let ids: Vec<&str> = gates.iter().filter_map(|g| g["id"].as_str()).collect();
    if ids != GATE_IDS {
        return Err(format!("gates are {ids:?}, expected {GATE_IDS:?}"));
    }
    let tarball = format!("dist/tauten-v{version}-x86_64-unknown-linux-gnu.tar.gz");
    let artifacts = json!([tarball, format!("{tarball}.sha256")]);
    for (gate, id) in gates.iter().zip(GATE_IDS) {
        let argv = json!(expected_argv(id, toolchain));
        if gate["argv"] != argv {
            return Err(format!("gate {id} runs {}, expected {argv}", gate["argv"]));
        }
        if gate["timeout_seconds"].as_u64().unwrap_or(0) == 0 {
            return Err(format!("gate {id} has no time limit"));
        }
        let outputs = if id == "package" {
            artifacts.clone()
        } else {
            json!([])
        };
        if gate["outputs"] != outputs {
            return Err(format!(
                "gate {id} outputs {}, expected {outputs}",
                gate["outputs"]
            ));
        }
    }
    if profile["artifacts"] != artifacts {
        return Err(format!(
            "artifacts are {}, expected {artifacts}",
            profile["artifacts"]
        ));
    }
    Ok(())
}

/// The toolchain image of `docker/Dockerfile`, as (name with tag, digest).
fn toolchain_image(dockerfile: &str) -> Option<(&str, &str)> {
    let arg = |name: &str| dockerfile.lines().find_map(|l| l.strip_prefix(name));
    Some((
        arg("ARG PROOFS_TOOLCHAIN_URL=")?,
        arg("ARG PROOFS_TOOLCHAIN_SHA256=")?,
    ))
}

/// Reads a compose file, with its `<<` merges applied and without its `x-` templates, which
/// Docker Compose ignores.
fn compose_file(text: &str) -> Result<Value, String> {
    let mut file: yaml_serde::Value = yaml_serde::from_str(text).map_err(|e| e.to_string())?;
    file.apply_merge().map_err(|e| e.to_string())?;
    let mut file = serde_json::to_value(file).map_err(|e| e.to_string())?;
    if let Some(keys) = file.as_object_mut() {
        keys.retain(|key, _| !key.starts_with("x-"));
    }
    Ok(file)
}

/// `compose.yaml`: the documented local gates, and the service that `package` runs in.
fn expected_compose(image: &str, toolchain: &str) -> Value {
    let cache = |source: &str, target: &str| json!(format!("{source}:{target}"));
    let service = |writable: bool, root: &str, command: Value| {
        let mut checkout = json!({"type": "bind", "source": ".", "target": "/work/tauten"});
        if !writable {
            checkout["read_only"] = json!(true);
        }
        json!({
            "image": format!("${{TAUTEN_IMAGE:-{image}}}"),
            "pull_policy": "missing",
            "working_dir": "/work/tauten",
            "init": true,
            "entrypoint": ["nice", "-n", "19", "ionice", "-c3", "sh", "/work/tauten/docker/entry.sh"],
            "cpus": "${TAUTEN_CPUS:-12}",
            "mem_limit": "${TAUTEN_MEMORY:-12g}",
            "memswap_limit": "${TAUTEN_MEMORY:-12g}",
            "cpu_shares": 512,
            "pids_limit": 2048,
            "environment": {
                "CARGO_BUILD_JOBS": "${TAUTEN_JOBS:-12}",
                "CARGO_TARGET_DIR": "/cache/target",
                "CARGO_HOME": "/tmp/cargo",
                "TAUTEN_LAKE_CACHE": "/cache/lake",
                "GIT_CONFIG_COUNT": "1",
                "GIT_CONFIG_KEY_0": "safe.directory",
                "GIT_CONFIG_VALUE_0": "/work/tauten",
                "TAUTEN_GATE_ROOT": root,
            },
            "volumes": [
                checkout,
                cache("cargo-target", "/cache/target"),
                cache("cargo-registry", "/tmp/cargo/registry"),
                cache("cargo-git", "/tmp/cargo/git"),
                cache("lake-cache", "/cache/lake"),
            ],
            "command": command,
        })
    };
    let nightly = format!("+{toolchain}");
    let as_owner = "${TAUTEN_GATE_ROOT:-0}";
    let gate = json!(["cargo", nightly, "run", "-p", "xtask", "--", "gate"]);
    let mut dev = service(true, as_owner, json!(["bash"]));
    dev["profiles"] = json!(["dev"]);
    json!({
        "name": "tauten",
        "services": {
            "gate": service(false, as_owner, gate),
            "proofs": service(false, "1", json!(["bash", "proofs/gate.sh"])),
            "dev": dev,
        },
        "volumes": {"cargo-target": null, "cargo-registry": null, "cargo-git": null, "lake-cache": null},
    })
}

/// `docker/ci.yaml`: empty caches and a CPU limit, and nothing else.
fn expected_overrides() -> Value {
    let empty = |target: &str| json!({"type": "volume", "target": target});
    let cold = json!({
        "cpus": 6,
        "environment": {"CARGO_BUILD_JOBS": "6"},
        "volumes": [
            empty("/cache/target"),
            empty("/tmp/cargo/registry"),
            empty("/tmp/cargo/git"),
            empty("/cache/lake"),
        ],
    });
    json!({"services": {"gate": cold, "proofs": cold, "dev": cold}})
}

/// The places where two documents differ, as `path: found, expected`.
fn differences(at: &str, found: &Value, expected: &Value, out: &mut Vec<String>) {
    if let (Value::Object(a), Value::Object(b)) = (found, expected) {
        let keys: BTreeSet<&String> = a.keys().chain(b.keys()).collect();
        for key in keys {
            let at = if at.is_empty() {
                key.clone()
            } else {
                format!("{at}.{key}")
            };
            match (a.get(key), b.get(key)) {
                (Some(x), Some(y)) => differences(&at, x, y, out),
                (Some(x), None) => out.push(format!("{at} is {x}, and nothing is expected there")),
                (None, _) => out.push(format!("{at} is missing")),
            }
        }
    } else if found != expected {
        out.push(format!("{at} is {found}, expected {expected}"));
    }
}

fn check_compose(text: &str, expected: &Value) -> Result<(), String> {
    let mut wrong = Vec::new();
    differences("", &compose_file(text)?, expected, &mut wrong);
    if wrong.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{} (the expected file is in crates/xtask/src/ci_profile.rs)",
        wrong.join("; ")
    ))
}

/// Test programs of the referee that its gate does not run. `compare_reports.py` compares two
/// revisions, so it is a tool and not a test.
fn unlisted_tests(gate: &str, tests: &[String]) -> Vec<String> {
    let run: Vec<&str> = gate
        .lines()
        .map(str::trim_start)
        .filter(|l| !l.starts_with('#'))
        .collect();
    tests
        .iter()
        .filter(|t| t.ends_with(".py") && *t != "compare_reports.py")
        .filter(|t| {
            !run.iter()
                .any(|l| l.contains(&format!("python3 tests/{t}")))
        })
        .cloned()
        .collect()
}

pub fn check(root: &Path) -> Result<(), String> {
    let profile: Value = serde_json::from_str(&read(root, ".ci/pilot.json")?)
        .map_err(|e| format!("invalid .ci/pilot.json: {e}"))?;
    let parse = |path| -> Result<toml::Value, String> {
        toml::from_str(&read(root, path)?).map_err(|e| format!("invalid {path}: {e}"))
    };
    let (cargo, rustup) = (parse("Cargo.toml")?, parse("rust-toolchain.toml")?);
    let version = cargo["workspace"]["package"]["version"]
        .as_str()
        .ok_or("no workspace version in Cargo.toml")?;
    let toolchain = rustup["toolchain"]["channel"]
        .as_str()
        .ok_or("no channel in rust-toolchain.toml")?;
    check_profile(&profile, version, toolchain).map_err(|e| format!(".ci/pilot.json: {e}"))?;

    let dockerfile = read(root, "docker/Dockerfile")?;
    let (image, digest) =
        toolchain_image(&dockerfile).ok_or("no toolchain image in docker/Dockerfile")?;
    let compose = expected_compose(&format!("{image}@sha256:{digest}"), toolchain);
    for (path, expected) in [
        ("compose.yaml", compose),
        ("docker/ci.yaml", expected_overrides()),
    ] {
        check_compose(&read(root, path)?, &expected).map_err(|e| format!("{path}: {e}"))?;
    }
    let pin = format!("image: {image}");
    if !read(root, ".github/workflows/ci.yml")?
        .lines()
        .any(|l| l.trim() == pin)
    {
        return Err(format!(
            "ci.yml does not use the toolchain of docker/Dockerfile (`{pin}`)"
        ));
    }

    let mut tests = Vec::new();
    for entry in fs::read_dir(root.join("tools/alloy-referee/tests")).map_err(|e| e.to_string())? {
        tests.push(
            entry
                .map_err(|e| e.to_string())?
                .file_name()
                .to_string_lossy()
                .into_owned(),
        );
    }
    let unlisted = unlisted_tests(&read(root, "tools/alloy-referee/gate.sh")?, &tests);
    if !unlisted.is_empty() {
        return Err(format!(
            "tools/alloy-referee/gate.sh does not run {unlisted:?}"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOOLCHAIN: &str = "nightly-2026-09-17";

    fn committed() -> (Value, String) {
        let profile: Value = serde_json::from_str(include_str!("../../../.ci/pilot.json")).unwrap();
        let version = profile["version"].as_str().unwrap().to_owned();
        (profile, version)
    }

    #[test]
    fn the_committed_profile_passes() {
        assert_eq!(check(&crate::repo_root()), Ok(()));
    }

    #[test]
    fn every_change_that_runs_less_is_refused() {
        type Change = fn(&mut Value);
        let changes: [(&str, Change); 9] = [
            ("gates are", |p| {
                drop(p["gates"].as_array_mut().unwrap().remove(0))
            }),
            ("gates are", |p| {
                drop(p["gates"].as_array_mut().unwrap().remove(1))
            }),
            ("gates are", |p| {
                drop(p["gates"].as_array_mut().unwrap().remove(2))
            }),
            ("gates are", |p| {
                drop(p["gates"].as_array_mut().unwrap().remove(3))
            }),
            ("gate proofs runs", |p| {
                p["gates"][1]["argv"] = json!(["true"])
            }),
            ("gate referee runs", |p| {
                p["gates"][2]["argv"]
                    .as_array_mut()
                    .unwrap()
                    .push("--help".into());
            }),
            ("gate workspace has no time limit", |p| {
                p["gates"][0]["timeout_seconds"] = json!(0)
            }),
            ("gate package outputs", |p| {
                drop(p["gates"][3]["outputs"].as_array_mut().unwrap().pop());
            }),
            ("artifacts are", |p| {
                drop(p["artifacts"].as_array_mut().unwrap().pop())
            }),
        ];
        for (message, change) in changes {
            let (mut profile, version) = committed();
            change(&mut profile);
            let error = check_profile(&profile, &version, TOOLCHAIN).unwrap_err();
            assert!(error.starts_with(message), "{error}");
        }
    }

    #[test]
    fn another_version_or_toolchain_is_refused() {
        let (profile, version) = committed();
        assert_eq!(check_profile(&profile, &version, TOOLCHAIN), Ok(()));
        let error = check_profile(&profile, "99.0.0", TOOLCHAIN).unwrap_err();
        assert!(error.contains("99.0.0"), "{error}");
        assert!(check_profile(&profile, &version, "nightly-2027-01-01").is_err());
    }

    /// The faults that an independent check of this CI planted, and that qualified.
    #[test]
    fn a_compose_file_that_runs_something_else_is_refused() {
        const COLD: &str = include_str!("../../../docker/ci.yaml");
        const COMPOSE: &str = include_str!("../../../compose.yaml");
        let dockerfile = include_str!("../../../docker/Dockerfile");
        let (image, digest) = toolchain_image(dockerfile).unwrap();
        let compose = expected_compose(&format!("{image}@sha256:{digest}"), TOOLCHAIN);
        let overrides = expected_overrides();
        assert_eq!(check_compose(COMPOSE, &compose), Ok(()));
        assert_eq!(check_compose(COLD, &overrides), Ok(()));

        let root = "TAUTEN_GATE_ROOT: \"1\"";
        for (file, expected, from, to, message) in [
            (
                COLD,
                &overrides,
                "gate: *cold",
                "gate: { <<: *cold, entrypoint: [\"true\"] }",
                "services.gate.entrypoint",
            ),
            (
                COLD,
                &overrides,
                "cpus: 6",
                "cpus: 6\n  image: old:v2.1.0",
                "services.gate.image",
            ),
            (
                COLD,
                &overrides,
                "  proofs: *cold\n",
                "",
                "services.proofs is missing",
            ),
            (
                COLD,
                &overrides,
                "CARGO_BUILD_JOBS: \"6\"",
                "TAUTEN_CALIBRATE_SHARD: 19/20",
                "environment.TAUTEN_CALIBRATE_SHARD",
            ),
            (
                COLD,
                &overrides,
                "services:\n",
                "include: [other.yaml]\nservices:\n",
                "include",
            ),
            (
                COMPOSE,
                &compose,
                root,
                "TAUTEN_GATE_ROOT: \"1\"\n      TAUTEN_CALIBRATE_SHARD: 19/20",
                "services.proofs.environment.TAUTEN_CALIBRATE_SHARD",
            ),
            (COMPOSE, &compose, digest, "0000", "services.gate.image"),
            (
                COMPOSE,
                &compose,
                "\"/work/tauten/docker/entry.sh\"]",
                "\"-c\", \"true\"]",
                "services.gate.entrypoint",
            ),
            (
                COMPOSE,
                &compose,
                "[\"bash\", \"proofs/gate.sh\"]",
                "[\"true\"]",
                "services.proofs.command",
            ),
            (
                COMPOSE,
                &compose,
                "target: /work/tauten\n      read_only: true",
                "target: /work/tauten",
                "services.gate.volumes",
            ),
        ] {
            assert!(file.contains(from), "{from}");
            let error = check_compose(&file.replacen(from, to, 1), expected).unwrap_err();
            assert!(error.contains(message), "{message}: {error}");
        }
    }

    #[test]
    fn a_test_program_outside_the_referee_gate_is_named() {
        let gate = "python3 tests/test_a.py\n# python3 tests/test_b.py\n";
        let tests = ["test_a.py", "test_b.py", "models", "compare_reports.py"].map(String::from);
        assert_eq!(unlisted_tests(gate, &tests), ["test_b.py"]);
    }
}
