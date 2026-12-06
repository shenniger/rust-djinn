//! A failing precondition is caught at the boundary,
//! and the verified function is not run outside its contract.
use checked_call::{glue, spec};

#[test]
fn rust_api_glue() {
    assert_eq!(glue::clamp_to(15, 0, 10), Ok(10));
    let e = glue::clamp_to(5, 10, 0).unwrap_err();
    assert_eq!((e.function, e.clause, e.requires), ("clamp", 1, "lo <= hi"));
    assert_eq!(e.to_string(), "precondition of `clamp` does not hold: requires #1 `lo <= hi`");
    assert_eq!(glue::scaled_sum(&[10, 20, 30], 10), Ok(6));
    // the second requires (`d <= 1024`) fails: named by its index
    let e = glue::scaled_sum(&[10], 4096).unwrap_err();
    assert_eq!((e.function, e.clause), ("scale_down", 2));
    // without the check, `scale_down(x, 0)` would divide by zero
    assert_eq!(glue::scaled_sum(&[10], 0).unwrap_err().clause, 1);
    assert_eq!(glue::eighth(64), 8);
}

#[test]
fn executable_preconditions() {
    assert!(spec::clamp_pre(0, 1, 2));
    assert!(!spec::clamp_pre(0, 2, 1));
    assert!(spec::scale_down_pre(5, 1024) && !spec::scale_down_pre(5, 1025) && !spec::scale_down_pre(5, 0));
}
