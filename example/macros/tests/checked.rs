//! The checked calls of generated declarations: `djinn!` emits the
//! companions for a declaration whatever produced it.

#[test]
fn checked_call_of_a_generated_fn() {
    assert_eq!(macrodemo::clamp_u8_checked(5, 10, 20), Ok(10));
    assert!(macrodemo::clamp_u8_pre(5, 10, 20));
    let e = macrodemo::clamp_u8_checked(5, 20, 10).unwrap_err();
    assert_eq!((e.function, e.clause), ("clamp_u8", 1));
    assert_eq!(macrodemo::clamp_mid_checked(-4, 0, 3), Ok(0));
    assert_eq!(macrodemo::clamp_u32(7, 1, 5), 5);
}
