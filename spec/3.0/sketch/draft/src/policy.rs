//! May this draft go out?
use tauten::design::Data;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub struct Draft { pub approved: bool, pub blocked: bool }

pub fn may_publish(draft: &Draft) -> bool { draft.approved && !draft.blocked }

/// The first attempt, kept as a control: approval was given, and a block came later.
pub fn first_attempt(draft: &Draft) -> bool { draft.approved }

/// What is promised, as the answers that are right for each draft. It can say that the function is wrong without
/// calling it.
#[tauten::law(of = may_publish)]
pub fn goes_out_when_approved_and_not_blocked(draft: &Draft, out: &bool) -> bool {
    match (draft.approved, draft.blocked) {
        (true, false) => *out,
        (false, _) | (true, true) => !*out,
    }
}
/// A law that is true and says too little, kept as a control: it allows a function that lets nothing out.
pub fn nothing_goes_out_unapproved(draft: &Draft, out: &bool) -> bool { draft.approved || !*out }

#[tauten::case(of = may_publish, gives = true)]
pub fn approved() -> Draft { Draft { approved: true, blocked: false } }
#[tauten::case(of = may_publish, gives = false)]
pub fn waiting() -> Draft { Draft { approved: false, blocked: false } }
/// The draft that the first attempt let out.
#[tauten::case(of = may_publish, gives = false)]
pub fn blocked_later() -> Draft { Draft { approved: true, blocked: true } }

/// What a file of a draft says: `approved` and `blocked`, each on a line of its own or absent, an empty line, the page.
pub fn parse(file: &[u8]) -> Option<(Draft, &[u8])> {
    let mut draft = Draft { approved: false, blocked: false };
    let mut rest = file;
    loop {
        let end = rest.iter().position(|b| *b == b'\n')?;
        let (line, after) = (&rest[..end], &rest[end + 1..]);
        match line {
            b"" => return Some((draft, after)),
            b"approved" if !draft.approved => draft.approved = true,
            b"blocked" if !draft.blocked => draft.blocked = true,
            _ => return None,
        }
        rest = after;
    }
}
