//! VARIANT 2: what `stated` means at the first tier. The page: "the statement exists, compiles, has kernel shape, does
//! not reach its function, and its witnesses are present" (w12:20), witnesses keyed by the body (w04:214), and a
//! lookup of determination records for the current key (w12:74). The variant: the statement alone.

#[derive(Debug, Clone, Copy)]
pub struct Situation { pub law: bool, pub sound_law: bool, pub witnesses_fit_body: bool, pub determination_cached: bool }

/// Tier a by the page, for a function whose grade rests on a determination record or on witnesses.
pub fn stated_by_the_page(s: Situation, determined: bool) -> bool { s.law && if determined { s.determination_cached } else { s.witnesses_fit_body } }
pub fn stated_by_the_variant(s: Situation, _: bool) -> bool { s.law }
/// Tier b runs the verifier and replays witnesses, so it needs no cache; stale witnesses are red here in both.
pub fn tier_b(s: Situation, determined: bool) -> bool { s.law && s.sound_law && (determined || s.witnesses_fit_body) }

pub const SITUATIONS: [(&str, Situation); 5] = [
    ("clean checkout, qualified", Situation { law: true, sound_law: true, witnesses_fit_body: true, determination_cached: false }),
    ("body edited, still right", Situation { law: true, sound_law: true, witnesses_fit_body: false, determination_cached: false }),
    ("after tier b", Situation { law: true, sound_law: true, witnesses_fit_body: true, determination_cached: true }),
    ("no law", Situation { law: false, sound_law: false, witnesses_fit_body: false, determination_cached: false }),
    ("a law that says nothing", Situation { law: true, sound_law: false, witnesses_fit_body: false, determination_cached: false }),
];
