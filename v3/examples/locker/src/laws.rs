//! What has to be true of each answer, for every input. A law is a function of ordinary Rust: a test can call it too.
use crate::decide::{CENTS_A_DAY, Denied, Door, Event, Locker, Size, charge, first_free, fits, may_open, next};

/// How long the shortest side may be, in centimetres.
fn width(size: Size) -> u32 {
    match size {
        Size::Small => 10,
        Size::Medium => 25,
        Size::Large => 50,
    }
}

/// A parcel fits exactly where the locker is as wide as the parcel.
#[cfg_attr(tauten_reader, tauten::law)]
pub fn fits_by_width(parcel: Size, locker: Size) -> bool { fits(parcel, locker) == (width(parcel) <= width(locker)) }

/// The first two days are free, each later day costs the same, and after the fourteenth the parcel is gone.
#[cfg_attr(tauten_reader, tauten::law)]
pub fn a_day_more_costs_a_day(days: u32) -> bool {
    match charge(days) {
        Some(cents) => days <= 14 && (if days <= 2 { cents == 0 } else { charge(days - 1) == Some(cents - CENTS_A_DAY) }),
        None => days > 14,
    }
}

/// The right code opens, unless three wrong ones were given before; and who is refused is told how many tries are left.
#[cfg_attr(tauten_reader, tauten::law)]
pub fn three_tries(code: u32, given: u32, wrong: u32) -> bool {
    match may_open(code, given, wrong) {
        Ok(()) => code == given && wrong < 3,
        Err(Denied::Blocked) => wrong >= 3,
        Err(Denied::WrongCode { left }) => code != given && wrong < 3 && left + wrong == 2,
    }
}

/// A shut door opens for the code only, and the alarm ends by a reset only.
#[cfg_attr(tauten_reader, tauten::law)]
pub fn the_door_keeps_shut(door: Door, event: Event) -> bool {
    let after = next(door, event);
    match door {
        Door::Shut => matches!(after, Door::Open) == matches!(event, Event::Unlocked) && !matches!(after, Door::Alarm),
        Door::Open => match event {
            Event::Closed => matches!(after, Door::Shut),
            Event::LeftOpen => matches!(after, Door::Alarm),
            _ => matches!(after, Door::Open),
        },
        Door::Alarm => matches!(after, Door::Shut) == matches!(event, Event::Reset) && !matches!(after, Door::Open),
    }
}

fn takes(locker: Locker, parcel: Size) -> bool { !locker.taken && width(parcel) <= width(locker.size) }

/// The locker that is found takes the parcel, and none before it does; `k` is any place of the wall.
#[cfg_attr(tauten_reader, tauten::law)]
pub fn none_before_takes_it(wall: &[Locker], parcel: Size, k: usize) -> bool {
    match first_free(wall, parcel) {
        Some(i) => i < wall.len() && takes(wall[i], parcel) && (k >= i || !takes(wall[k], parcel)),
        None => k >= wall.len() || !takes(wall[k], parcel),
    }
}
