// A subject that only has the old `version` method does not satisfy
// `Stamped::verify`: it needs `Marked`.
use tauten::evidence;

pub struct Queue {
    jobs: Vec<u32>,
    version: u64,
}

impl Queue {
    fn version(&self) -> u64 {
        self.version
    }
}

#[evidence(subject = Queue)]
pub struct Queued {
    at: usize,
}

fn later(stamp: tauten::origin::Stamped<Queued>, queue: &Queue) {
    let _ = stamp.verify(queue);
}

fn main() {}
