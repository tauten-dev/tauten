//! The same program without the rules: bare types, effects where they are needed. Same output, same statuses.
use std::{collections::BTreeMap, fs, io, io::Write, path::{Path, PathBuf}};

// region: types
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outcome { Accepted, UnknownKey, BadSignature, Malformed }
// end

// region: decisions
fn parse_policy(bytes: &[u8]) -> Result<BTreeMap<&str, &str>, String> {
    let text = std::str::from_utf8(bytes).map_err(|_| "policy: not text\n")?;
    let mut keys = BTreeMap::new();
    for (n, line) in text.lines().enumerate().filter(|(_, l)| !l.is_empty()) {
        let (id, secret) = line.strip_prefix("allow ").and_then(|l| l.split_once(' '))
            .filter(|(id, _)| !id.is_empty() && id.chars().all(|c| c.is_ascii_alphanumeric()))
            .ok_or_else(|| format!("policy: line {} is not `allow <key> <secret>`\n", n + 1))?;
        if keys.insert(id, secret).is_some() { return Err("policy: a key is allowed twice\n".into()) }
    }
    Ok(keys)
}
fn sign(secret: &str, body: &str) -> u64 {
    secret.bytes().chain(body.bytes()).chain(secret.bytes()).fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3))
}
fn judge(keys: &BTreeMap<&str, &str>, file: &[u8]) -> Outcome {
    let claim = || {
        let (key, rest) = std::str::from_utf8(file).ok()?.strip_prefix("key ")?.split_once('\n')?;
        let (sig, body) = rest.strip_prefix("sig ")?.split_once('\n')?;
        (!key.is_empty() && key.chars().all(|c| c.is_ascii_alphanumeric())).then_some((key, u64::from_str_radix(sig, 16).ok()?, body))
    };
    let Some((key, sig, body)) = claim() else { return Outcome::Malformed };
    match keys.get(key) {
        None => Outcome::UnknownKey,
        Some(secret) if sign(secret, body) == sig => Outcome::Accepted,
        Some(_) => Outcome::BadSignature,
    }
}
// end

// region: arguments
const HELP: &str = "usage: batch [--repo DIR] check [--policy FILE] [--quiet]\n";
pub fn main(args: &[String]) -> u8 {
    let usage = |why: String| { eprint!("{why}\n{HELP}"); 2 };
    let (mut repo, mut policy, mut quiet, mut verb) = (PathBuf::from("."), None, false, false);
    let mut words = args.iter();
    while let Some(word) = words.next() {
        match word.as_str() {
            "--help" => { print!("{HELP}"); return 0 }
            "--version" => { println!("batch 0.0.0"); return 0 }
            "--repo" => match words.next() { Some(d) => repo = d.into(), None => return usage("--repo needs a directory".into()) },
            "--policy" => match words.next() { Some(f) => policy = Some(PathBuf::from(f)), None => return usage("--policy needs a file".into()) },
            "--quiet" => quiet = true,
            "check" if !verb => verb = true,
            other => return usage(format!("unknown argument `{other}`")),
        }
    }
    if !verb { return usage("no command".into()) }
    match check(&repo, &policy.unwrap_or_else(|| repo.join("policy.txt")), quiet) {
        Ok(true) => 0,
        Ok(false) => 1,
        Err(why) => { eprint!("{why}"); 2 }
    }
}
// end

// region: effects
fn check(repo: &Path, policy: &Path, quiet: bool) -> Result<bool, String> {
    let policy = fs::read(policy).map_err(|_| "policy: cannot be read\n")?; // effect
    let keys = parse_policy(&policy)?;
    let mut claims = vec![];
    walk(&repo.join("claims"), &mut claims).map_err(|_| "claims: cannot be listed\n")?; // effect
    claims.sort();
    let (mut ledger, mut accepted) = (String::new(), 0);
    for path in &claims {
        let name = path.strip_prefix(repo).unwrap_or(path).display();
        let outcome = judge(&keys, &fs::read(path).map_err(|_| format!("{name}: cannot be read\n"))?); // effect
        accepted += usize::from(outcome == Outcome::Accepted);
        ledger += &format!("{outcome:?} {name}\n");
    }
    publish(&repo.join("ledger.txt"), ledger.as_bytes()).map_err(|_| "ledger.txt: cannot be written\n")?; // effect
    if !quiet {
        write!(io::stdout(), "{} claims, {accepted} accepted\n", claims.len()).map_err(|e| e.to_string())?; // effect
    }
    Ok(accepted == claims.len())
}
fn walk(dir: &Path, found: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() { walk(&path, found)? } else if path.extension().is_some_and(|e| e == "claim") { found.push(path) }
    }
    Ok(())
}
// end

/// A library gives this one to both programs.
use sketch_proposed::real::publish;
