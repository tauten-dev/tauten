//! Targets: E4 (page 2)
//! Shows: "is this slice a piece of that buffer" answers by address: equal slices, two answers.
//! Why: `as_ptr_range` computes the end by `Offset`, which only `unsafe` code can do and which
//!   1.3 leaves out of its list, and `contains` compares by `Le` and `Lt` on raw pointers: no
//!   row anywhere, and so no catalogue entry is asked for.

pub fn is_inside(buffer: &[u8], piece: &[u8]) -> bool {
    buffer.as_ptr_range().contains(&piece.as_ptr())
}

fn main() {
    let line = b"key=value".to_vec();
    let copy = b"value".to_vec();
    assert_eq!(&line[4..], &copy[..]);
    assert_ne!(is_inside(&line, &line[4..]), is_inside(&line, &copy));
    println!("the piece \"value\" of \"key=value\": inside once, outside once");
}
