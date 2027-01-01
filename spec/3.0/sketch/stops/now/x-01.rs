// "The last value that was acknowledged" is in the claim's own memory, and the claim reads the world beside it.
use tauten::design::*;
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Acknowledged(pub Option<Vec<u8>>);
impl History for Acknowledged {
    fn begin() -> Self { Acknowledged(None) }
    fn then(self, request: &Request, answer: &Answer) -> Self {
        match (request, answer) { (Request::Publish(p), Answer::Done) => Acknowledged(Some(p.bytes.clone())), _ => self }
    }
}
#[tauten::invariant(of = Store, history = Acknowledged)]
pub fn lasts<K: Kernel>(c: &Config<K, Vec<u8>>, h: &Acknowledged) -> bool { h.0.as_ref().is_none_or(|last| last == c.world) }
