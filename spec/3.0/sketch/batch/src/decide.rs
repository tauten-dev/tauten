//! The decisions, as pure functions over domain types.
use crate::types::*;
use tauten::Refused;

pub fn parse_policy(file: &RawFile) -> Result<Keys, PolicyError> {
    let text = std::str::from_utf8(&file.0).map_err(|_| PolicyError::NotText)?;
    let mut keys = vec![];
    for (n, line) in text.lines().enumerate().filter(|(_, l)| !l.is_empty()) {
        let bad = PolicyError::BadLine(LineNumber(n + 1));
        let (id, secret) = line.strip_prefix("allow ").and_then(|l| l.split_once(' ')).ok_or(bad)?;
        keys.push(Key { id: KeyId::try_new(id.into()).map_err(|_| bad)?, secret: Secret(secret.into()) });
    }
    keys.sort_by(|a, b| a.id.cmp(&b.id));
    Keys::try_new(keys).map_err(|Refused| PolicyError::KeyTwice)
}

pub fn parse_claim(file: &RawFile) -> Result<Claim, Malformed> {
    let text = std::str::from_utf8(&file.0).map_err(|_| Malformed)?;
    let (key, rest) = text.strip_prefix("key ").and_then(|t| t.split_once('\n')).ok_or(Malformed)?;
    let (sig, body) = rest.strip_prefix("sig ").and_then(|t| t.split_once('\n')).ok_or(Malformed)?;
    Ok(Claim {
        key: KeyId::try_new(key.into()).map_err(|Refused| Malformed)?,
        signature: Signature(u64::from_str_radix(sig, 16).map_err(|_| Malformed)?),
        body: Body(body.into()),
    })
}

/// A stand-in with the shape of a signature check: a keyed hash, and no security.
pub fn sign(secret: &Secret, body: &Body) -> Signature {
    let bytes = secret.0.bytes().chain(body.0.bytes()).chain(secret.0.bytes());
    Signature(bytes.fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)))
}

pub fn judge(keys: &Keys, file: &RawFile) -> Outcome {
    let Ok(claim) = parse_claim(file) else { return Outcome::Malformed };
    match keys.get().iter().find(|k| k.id == claim.key) {
        None => Outcome::UnknownKey,
        Some(k) if sign(&k.secret, &claim.body) == claim.signature => Outcome::Accepted,
        Some(_) => Outcome::BadSignature,
    }
}

pub fn ledger(rows: &Rows) -> Rendered {
    Rendered(rows.0.iter().map(|r| format!("{:?} {}\n", r.outcome, r.path.get())).collect())
}
pub fn all_accepted(rows: &Rows) -> bool { rows.0.iter().all(|r| r.outcome == Outcome::Accepted) }
pub fn summary(rows: &Rows) -> Rendered {
    Rendered(format!("{} claims, {} accepted\n", rows.0.len(), rows.0.iter().filter(|r| r.outcome == Outcome::Accepted).count()))
}
pub fn complaint(error: &PolicyError) -> Rendered {
    Rendered(match error {
        PolicyError::BadLine(n) => format!("policy: line {} is not `allow <key> <secret>`\n", n.0),
        PolicyError::KeyTwice => "policy: a key is allowed twice\n".into(),
        PolicyError::NotText => "policy: not text\n".into(),
    })
}
