//! Targets: C (page 3)
//! Shows: a write through a pointer to bytes.
//! Why: the pointer that is written through does not name the type, so no row does.

use stand_ins::Refined;

stand_ins::refined! {
    #[derive(Debug)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

pub fn clear(port: &mut UserPort) {
    let bytes = (port as *mut UserPort).cast::<u8>();
    for i in 0..size_of::<UserPort>() {
        unsafe { *bytes.add(i) = 0 }
    }
}

fn main() {
    let mut port = UserPort::try_new(8080).unwrap();
    clear(&mut port);
    assert!(!port.holds());
    println!("a value of the type `UserPort`: {}", port.get());
}
