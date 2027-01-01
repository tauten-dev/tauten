// Sixteen random bytes. The name of the run itself comes with its start.
use tauten::design::*;
pub fn nonce(answer: Answer) -> Option<[u8; 16]> { match answer { Answer::Random(bytes) => Some(bytes), _ => None } }
pub fn run<C, E>(input: &Input<C, E>) -> Option<RunId> { match input { Input::Start { run, .. } => Some(*run), _ => None } }
