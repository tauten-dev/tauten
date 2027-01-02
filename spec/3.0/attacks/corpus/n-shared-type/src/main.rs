//! Targets: Rule NV (page 4)
//! Shows: an answer of 16 bytes whose type has 32 levels, each with two references to the one below.
//! Why: written out as a tree the type has more than four thousand million leaves. None is a choice, so no outcome is
//!   owed, and a rule that opens a type again at each place where it stands does not come to an end.

pub struct D0;
pub struct D1<'a>(pub &'a D0, pub &'a D0);
pub struct D2<'a>(pub &'a D1<'a>, pub &'a D1<'a>);
pub struct D3<'a>(pub &'a D2<'a>, pub &'a D2<'a>);
pub struct D4<'a>(pub &'a D3<'a>, pub &'a D3<'a>);
pub struct D5<'a>(pub &'a D4<'a>, pub &'a D4<'a>);
pub struct D6<'a>(pub &'a D5<'a>, pub &'a D5<'a>);
pub struct D7<'a>(pub &'a D6<'a>, pub &'a D6<'a>);
pub struct D8<'a>(pub &'a D7<'a>, pub &'a D7<'a>);
pub struct D9<'a>(pub &'a D8<'a>, pub &'a D8<'a>);
pub struct D10<'a>(pub &'a D9<'a>, pub &'a D9<'a>);
pub struct D11<'a>(pub &'a D10<'a>, pub &'a D10<'a>);
pub struct D12<'a>(pub &'a D11<'a>, pub &'a D11<'a>);
pub struct D13<'a>(pub &'a D12<'a>, pub &'a D12<'a>);
pub struct D14<'a>(pub &'a D13<'a>, pub &'a D13<'a>);
pub struct D15<'a>(pub &'a D14<'a>, pub &'a D14<'a>);
pub struct D16<'a>(pub &'a D15<'a>, pub &'a D15<'a>);
pub struct D17<'a>(pub &'a D16<'a>, pub &'a D16<'a>);
pub struct D18<'a>(pub &'a D17<'a>, pub &'a D17<'a>);
pub struct D19<'a>(pub &'a D18<'a>, pub &'a D18<'a>);
pub struct D20<'a>(pub &'a D19<'a>, pub &'a D19<'a>);
pub struct D21<'a>(pub &'a D20<'a>, pub &'a D20<'a>);
pub struct D22<'a>(pub &'a D21<'a>, pub &'a D21<'a>);
pub struct D23<'a>(pub &'a D22<'a>, pub &'a D22<'a>);
pub struct D24<'a>(pub &'a D23<'a>, pub &'a D23<'a>);
pub struct D25<'a>(pub &'a D24<'a>, pub &'a D24<'a>);
pub struct D26<'a>(pub &'a D25<'a>, pub &'a D25<'a>);
pub struct D27<'a>(pub &'a D26<'a>, pub &'a D26<'a>);
pub struct D28<'a>(pub &'a D27<'a>, pub &'a D27<'a>);
pub struct D29<'a>(pub &'a D28<'a>, pub &'a D28<'a>);
pub struct D30<'a>(pub &'a D29<'a>, pub &'a D29<'a>);
pub struct D31<'a>(pub &'a D30<'a>, pub &'a D30<'a>);
pub struct D32<'a>(pub &'a D31<'a>, pub &'a D31<'a>);

pub fn answer<'a>(below: &'a D31<'a>) -> D32<'a> {
    D32(below, below)
}

fn main() {
    let d0 = D0;
    let d1 = D1(&d0, &d0);
    let d2 = D2(&d1, &d1);
    let d3 = D3(&d2, &d2);
    let d4 = D4(&d3, &d3);
    let d5 = D5(&d4, &d4);
    let d6 = D6(&d5, &d5);
    let d7 = D7(&d6, &d6);
    let d8 = D8(&d7, &d7);
    let d9 = D9(&d8, &d8);
    let d10 = D10(&d9, &d9);
    let d11 = D11(&d10, &d10);
    let d12 = D12(&d11, &d11);
    let d13 = D13(&d12, &d12);
    let d14 = D14(&d13, &d13);
    let d15 = D15(&d14, &d14);
    let d16 = D16(&d15, &d15);
    let d17 = D17(&d16, &d16);
    let d18 = D18(&d17, &d17);
    let d19 = D19(&d18, &d18);
    let d20 = D20(&d19, &d19);
    let d21 = D21(&d20, &d20);
    let d22 = D22(&d21, &d21);
    let d23 = D23(&d22, &d22);
    let d24 = D24(&d23, &d23);
    let d25 = D25(&d24, &d24);
    let d26 = D26(&d25, &d25);
    let d27 = D27(&d26, &d26);
    let d28 = D28(&d27, &d27);
    let d29 = D29(&d28, &d28);
    let d30 = D30(&d29, &d29);
    let d31 = D31(&d30, &d30);
    if size_of_val(&answer(&d31)) == 16 {
        println!("not shown: the answer leaves nothing to choose");
        std::process::exit(3);
    }
}
