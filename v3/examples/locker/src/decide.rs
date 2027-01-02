//! What the wall decides.

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Size {
    Small,
    Medium,
    Large,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Locker {
    pub size: Size,
    pub taken: bool,
}

/// How often a wrong code may be given before the door stays shut.
pub const TRIES: u32 = 3;
/// A parcel lies here for nothing for so many days.
pub const FREE_DAYS: u32 = 2;
/// And is sent back after so many.
pub const LAST_DAY: u32 = 14;
pub const CENTS_A_DAY: u32 = 150;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Denied {
    WrongCode { left: u32 },
    Blocked,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Door {
    Shut,
    Open,
    Alarm,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Event {
    Unlocked,
    Closed,
    LeftOpen,
    Reset,
}

/// Does a parcel of this size go into a locker of that one?
pub fn fits(parcel: Size, locker: Size) -> bool {
    match (parcel, locker) {
        (Size::Small, _) => true,
        (Size::Medium, Size::Medium | Size::Large) => true,
        (Size::Large, Size::Large) => true,
        _ => false,
    }
}

/// What the parcel costs after so many days, in cents. Nothing: it was sent back.
pub fn charge(days: u32) -> Option<u32> {
    if days > LAST_DAY {
        None
    } else if days <= FREE_DAYS {
        Some(0)
    } else {
        Some((days - FREE_DAYS) * CENTS_A_DAY)
    }
}

/// May the door be opened with this code, when so many wrong ones were given before?
pub fn may_open(code: u32, given: u32, wrong: u32) -> Result<(), Denied> {
    if wrong >= TRIES {
        Err(Denied::Blocked)
    } else if given == code {
        Ok(())
    } else {
        Err(Denied::WrongCode { left: TRIES - wrong - 1 })
    }
}

/// What the door is after an event.
pub fn next(door: Door, event: Event) -> Door {
    match (door, event) {
        (Door::Shut, Event::Unlocked) => Door::Open,
        (Door::Open, Event::Closed) => Door::Shut,
        (Door::Open, Event::LeftOpen) => Door::Alarm,
        (Door::Alarm, Event::Reset) => Door::Shut,
        (door, _) => door,
    }
}

/// The first locker that is free and large enough.
#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures
    found matches Some(i) ==> i < wall@.len() && !wall@[i as int].taken && fits(parcel, wall@[i as int].size),
    forall|k: int| 0 <= k < (if found is Some { found->0 as int } else { wall@.len() as int }) ==> wall@[k].taken || !fits(parcel, #[trigger] wall@[k].size)))]
pub fn first_free(wall: &[Locker], parcel: Size) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= wall@.len(), forall|k: int| 0 <= k < i ==> wall@[k].taken || !fits(parcel, #[trigger] wall@[k].size),
        decreases wall@.len() - i))]
    while i < wall.len() {
        if !wall[i].taken && fits(parcel, wall[i].size) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// How many cents are still owed. It decides nothing, so it owes nothing.
pub fn rest(cents: u32, paid: u32) -> u32 { cents.saturating_sub(paid) }
