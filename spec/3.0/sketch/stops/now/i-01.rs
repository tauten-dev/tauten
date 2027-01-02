// Raw mode answers with the size; a picture; back.
use tauten::design::*;
pub fn session() -> [Request; 3] { [Request::EnterRaw, Request::Draw("> ".into()), Request::LeaveRaw] }
pub fn rows(answer: &Answer) -> Option<u16> { match answer { Answer::Raw(size) => Some(size.rows), _ => None } }
