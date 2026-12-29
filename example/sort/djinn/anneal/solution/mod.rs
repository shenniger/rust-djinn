//! LLM-owned: the implementation of the `func`s of the specification.

/// Sorts `v` in place (selection sort).
pub fn sort(v: &mut Vec<i32>) {
    let s: &mut [i32] = v;
    let n = s.len();
    let mut i = 0;
    while i < n {
        // `k` is the position of the smallest element of `s[i..j]`.
        let mut k = i;
        let mut j = i + 1;
        while j < n {
            if s[j] < s[k] {
                k = j;
            }
            j += 1;
        }
        let a = s[i];
        let b = s[k];
        s[i] = b;
        s[k] = a;
        i += 1;
    }
}

/// The largest element of the non-empty `list`.
pub fn max(list: &[i32]) -> i32 {
    let n = list.len();
    let mut r = list[0];
    let mut i = 1;
    while i < n {
        let x = list[i];
        if x > r {
            r = x;
        }
        i += 1;
    }
    r
}
