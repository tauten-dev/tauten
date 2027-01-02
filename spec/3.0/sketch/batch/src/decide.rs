//! The decisions, as pure functions.
use crate::types::*;
use tauten::design::{Data, Pass, Refused, RunId};

pub fn parse_policy(file: &[u8]) -> Result<Keys, PolicyError> {
    let text = std::str::from_utf8(file).map_err(|_| PolicyError::NotText)?;
    let mut keys = vec![];
    for (n, line) in text.lines().enumerate().filter(|(_, l)| !l.is_empty()) {
        let bad = PolicyError::BadLine(n + 1);
        let (id, secret) = line.strip_prefix("allow ").and_then(|l| l.split_once(' ')).ok_or(bad)?;
        keys.push(Key { id: KeyId::try_new(id).map_err(|_| bad)?, secret: secret.into() });
    }
    keys.sort_by(|a, b| a.id.cmp(&b.id));
    Keys::try_new(keys).map_err(|Refused| PolicyError::KeyTwice)
}

pub fn parse_claim(file: &[u8]) -> Result<Claim, Malformed> {
    let text = std::str::from_utf8(file).map_err(|_| Malformed)?;
    let (key, rest) = text.strip_prefix("key ").and_then(|t| t.split_once('\n')).ok_or(Malformed)?;
    let (sig, body) = rest.strip_prefix("sig ").and_then(|t| t.split_once('\n')).ok_or(Malformed)?;
    Ok(Claim {
        key: KeyId::try_new(key).map_err(|Refused| Malformed)?,
        signature: u64::from_str_radix(sig, 16).map_err(|_| Malformed)?,
        body: body.into(),
    })
}

/// A stand-in with the shape of a signature check: a keyed hash, and no security.
pub fn sign(secret: &str, body: &str) -> u64 {
    let bytes = secret.bytes().chain(body.bytes()).chain(secret.bytes());
    bytes.fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3))
}

pub fn judge(keys: &Keys, file: &[u8]) -> Outcome {
    let Ok(claim) = parse_claim(file) else { return Outcome::Malformed };
    match keys.get().iter().find(|k| k.id == claim.key) {
        None => Outcome::UnknownKey,
        Some(k) if sign(&k.secret, &claim.body) == claim.signature => Outcome::Accepted,
        Some(_) => Outcome::BadSignature,
    }
}

/// The pass of `check`: every claim of this run was accepted.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct AllAccepted(RunId);
impl Pass for AllAccepted { fn run(&self) -> RunId { self.0 } }
pub fn all_accepted(rows: &[Row], run: RunId) -> Option<AllAccepted> {
    rows.iter().all(|r| r.outcome == Outcome::Accepted).then_some(AllAccepted(run))
}

pub fn ledger(rows: &[Row]) -> String { rows.iter().map(|r| format!("{:?} {}\n", r.outcome, r.path.get())).collect() }
pub fn summary(rows: &[Row]) -> String {
    format!("{} claims, {} accepted\n", rows.len(), rows.iter().filter(|r| r.outcome == Outcome::Accepted).count())
}
pub fn complaint(error: PolicyError) -> String {
    match error {
        PolicyError::BadLine(n) => format!("policy: line {n} is not `allow <key> <secret>`\n"),
        PolicyError::KeyTwice => "policy: a key is allowed twice\n".into(),
        PolicyError::NotText => "policy: not text\n".into(),
    }
}
