// "The last value that was acknowledged" is in the claim's own memory, and the claim reads the world beside it.
use tauten::design::*;
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Acknowledged(pub Option<Vec<u8>>, pub Option<Vec<u8>>);
impl<K: Kernel> History<K> for Acknowledged {
    fn begin() -> Self { Acknowledged(None, None) }
    fn told(self, input: &Input<K::Command, K::Event>, action: &Action<K::Pass>) -> Self {
        let last = if *input == Input::Answer(Answer::Done) { self.1.or(self.0) } else { self.0 };
        Acknowledged(last, match action { Action::Do(Request::Publish(p)) => Some(p.bytes.clone()), _ => None })
    }
}
#[tauten::invariant(of = Store, history = Acknowledged)]
pub fn lasts<K: Kernel>(c: &Config<K, Vec<u8>>, h: &Acknowledged) -> bool { h.0.as_ref().is_none_or(|last| last == c.world) }
