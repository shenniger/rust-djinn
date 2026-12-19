# Djinn by Example

Writing a specification feels different from writing code. At first, it's
a bit like fighting the borrow checker: you forget cases and djinn will push back.
After a while, you will get used to it.

The quickest way to get there is to watch it happen. This chapter walks
through nine small examples.

(Using Claude Code? The [djinn skill](install/step3-agent.md#optional-help-with-writing-specifications) knows these habits too, and can help you apply them.)

## 1. A binary search, without the search

In a sorted slice, find the first position whose value is at least `x`. In
Rust, you'd write a binary search, with two bounds to keep in step and an
off-by-one waiting to happen.

In djinn, you don't search at all. You ask yourself: if someone handed me the
answer, how would I *recognize* it?

```rust
djinn! {
    #[requires(for i in 1..v.len(): v[i - 1] <= v[i])]   // v is sorted
    pub fn lower_bound(v: &[i32], x: i32) -> r: usize {
        r <= v.len();
        for i in 0..r { v[i] < x; }          // everything before r is smaller than x...
        for i in r..v.len() { x <= v[i]; }   // ...and nothing from r on is
    }
}
```

That's the whole function. Notice what's missing: the word "binary". Picking
the algorithm is the agent's job, and if a faster one exists,
`cargo djinn optimize` can switch to it later without you changing a line.

**Takeaway: describe the answer, not the algorithm.** It's the most
important one, and every other example builds on it.

## 2. Absolute value, and what the smoke-test tells you

Here's an absolute value function. Can you spot the problem?

```rust
djinn! {
    pub fn abs(x: i32) -> r: i32 {
        r >= 0;
        r == x || r == -x;
    }
}
```

The smoke-test can:

```
existence   NO OUTPUT FOR SOME INPUT: x = -2147483648
```

The absolute value of `i32::MIN` is 2147483648, one more than the largest
`i32`. Arithmetic in a specification works on ordinary, unbounded math
integers, so `-x` is perfectly fine; it's the *output type* that can't hold
the answer. Change it to `-> r: i64`, and the problem disappears.

That's good news in disguise: inside your facts, you never have to think
about overflow. `a + b > c` means exactly what it means in math class. The
agent's code has to deal with machine integers and *prove* it never
overflows, but that's its problem, not yours.

It's also a good moment to get to know the smoke-test. Every time you stop
typing, it searches through small inputs to your specification, looking for
three kinds of trouble:

- **Ambiguous** means some input allows two answers. You forgot to say
  something.
- **No output** means some input allows no answer at all. Two of your facts
  clash for that input, or, as here, the output type is too small.
- **Contradiction** means *no* input has an answer. Two of your facts always
  clash.

It costs nothing and takes seconds. An agent costs money, and can spend a
long time trying to prove something that was never true. So the smoke-test
changes how you should think about repetition, too. In ordinary code, saying
the same thing twice is risky, because the copies drift apart. In a
specification, it's a free check: if you suspect "the result is never longer
than the input", write it down. If you were right, it costs little. If you
were wrong, the smoke-test just found you a bug.

(The smoke-test only tries *small* inputs, so "no problems found" is good
news, not a proof. And for some features, like structs, it says
`unsupported`. That just means it can't help there.)

**Takeaway: listen to the smoke-test, and make your output types big
enough.**

## 3. Sorting, and why counting matters

A first attempt at sorting might say: the output has the same length as the
input, every element of the input appears in the output, every element of
the output appears in the input, and the output is in order.

```rust
djinn! {
    pub fn sort(v: &[i32]) -> r: Vec<i32> {
        r.len() == v.len();
        for x in v { x in r; }
        for x in r { x in v; }
        for i in 1..r.len() { r[i - 1] <= r[i]; }
    }
}
```

It looks airtight. The smoke-test disagrees:

```
unambiguity  AMBIGUOUS
  v = [0, 1, 0]  admits both  r = [0, 1, 1]  and also  r = [0, 0, 1]
```

Membership doesn't care how *often* something appears. `[0, 1, 1]` has the
right length, contains only things from the input, and is sorted. It's just
wrong. The fix is to count:

```rust
djinn! {
    pub fn sort(v: &[i32]) -> r: Vec<i32> {
        r.len() == v.len();
        for x in v {
            r.iter().filter(|y| y == x).count() == v.iter().filter(|y| y == x).count();
        }
        for i in 1..r.len() { r[i - 1] <= r[i]; }
    }
}
```

That middle part, "`r` is a rearrangement of `v`", is an idea you'll want
again. Give it a name with a `rel`, a relation you can reuse:

```rust
djinn! {
    #[total]
    pub rel perm(v: &[i32]) -> t: Vec<i32> {
        t.len() == v.len();
        for x in v {
            t.iter().filter(|y| y == x).count() == v.iter().filter(|y| y == x).count();
        }
    }

    pub fn sort(v: &[i32]) -> r: Vec<i32> {
        perm(v) == r;                               // r is SOME rearrangement of v...
        for i in 1..r.len() { r[i - 1] <= r[i]; }   // ...namely the sorted one
    }
}
```

A `rel` is never implemented, and unlike a `fn`, it's allowed to have many
answers: a list has lots of rearrangements, and that's fine. `perm(v) == r`
doesn't "call" anything. It just says that `v` and `r` are related, and
`sort` picks out the one rearrangement that's in order. ([Rels](intermediate/rels.md)
has much more on this.)

**Takeaway: count, don't just check membership, and name the ideas you
reuse.**

## 4. Reversing a list in place

Functions can change their arguments, too. For a `&mut` parameter, the name
means its value at the end, and `old(name)` its value at the start:

```rust
djinn! {
    pub fn reverse(v: &mut Vec<i32>) {
        v.len() == old(v).len();
        for i in 0..v.len() {
            v[i] == old(v)[v.len() - 1 - i];
        }
    }
}
```

Look at the first line. It's easy to forget, and without it, the
specification says nothing about whether `v` might also have grown a few
extra elements at the end. When the output is a whole data structure, you
have to pin down *every* part of it: the length as well as the elements, every
field of a struct, and the elements you *didn't* change.

**Takeaway: say what every part of the output is.**

## 5. Finding the first match

Sometimes the smoke-test complains about ambiguity, and your first reaction
is "but any of those answers would be fine!" Take "the position of `x` in
`v`". If `x` appears twice, which position do you mean?

djinn insists that you decide, and usually that's a good thing: code that
returns "some match, depending on the implementation" is a classic source of
bugs that only show up after an optimization. So say which one you want:

```rust
djinn! {
    pub fn first_index(v: &[i32], x: i32) -> r: Option<usize> {
        if x in v {
            exists i: usize {
                r == Some(i);
                i < v.len();
                v[i] == x;                   // i is a match...
                for j in 0..i { v[j] != x; } // ...and no earlier position is
            }
        } else {
            r == None;
        }
    }
}
```

`exists i: usize { … }` introduces a helper value: "there is some `i` for
which all of this holds". Try deleting the `for j` line and watch the
smoke-test find a list with two matches.

(If you truly don't care which answer you get, there is a way to leave the
choice open: [`any`](intermediate/any.md). Use it rarely, though. It's the
one place where you give up control over what your program computes.)

**Takeaway: when several answers would do, say which one you want.**

## 6. A parser for free

If two functions are inverses of each other, like a printer and a parser,
you only need to write one of them. Define the other as "whatever the first
one maps back to this":

```rust
djinn! {
    pub fn print_digit(d: u8) -> s: Vec<u8> {
        s.len() == 1;
        s[0] == 48 + d % 10;        // 48 is '0'
    }

    #[requires(s in range(print_digit))]
    pub fn parse_digit(s: &[u8]) -> d: u8 {
        d < 10;
        print_digit(d) == s;        // the digit that prints as s
    }
}
```

`s in range(print_digit)` means "`s` is something `print_digit` can
produce". The parser never describes how to parse. It describes what a
correct parse *is*.

Now delete the `d < 10` line and look at what the smoke-test says:

```
unambiguity  AMBIGUOUS
  s = [48]  admits both  d = 10  and also  d = 0
```

Of course: `0` and `10` both print as `"0"`. For the parser to be
unambiguous, no two values may print the same way, and djinn checks that for
you without being asked. On a real file format, that's exactly the kind of
mistake that leads to security bugs. Here it's a smoke-test message.

The same idea scales up a long way. djinn's gzip example defines compression
as "anything that decompresses back to the input", and the agent figured out
the rest.

**Takeaway: write one direction, and get the other for free.**

## 7. Division, two ways

What should dividing by zero do? You have two honest choices, and djinn makes
you pick one.

The first is a **precondition**. It makes bad input the caller's problem:

```rust
djinn! {
    #[requires(b != 0)]
    pub fn divide(a: u32, b: u32) -> r: u32 {
        r == a / b;
    }
}
```

The implementation may assume `b != 0`. Other djinn functions that call
`divide` have to *prove* they never pass zero, and ordinary Rust callers are
trusted to check. (If you'd rather check at runtime, djinn also generates
`divide_checked(a, b)`, which returns an error instead of calling `divide`
with bad input.)

The second is to make the error **part of the answer**:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DivError { ByZero }

djinn! {
    pub fn divide(a: u32, b: u32) -> r: Result<u32, DivError> {
        if b == 0 {
            r == Err(DivError::ByZero);
        } else {
            exists q: u32 { q == a / b; r == Ok(q); }
        }
    }
}
```

A good rule of thumb: use a precondition when the caller already knows the
input is fine, and an error when the input comes from the outside world. A
file, a network message or a user's typing should never be able to break a
precondition.

**Takeaway: decide who checks the input.**

## 8. Counting words

Strings in djinn are their bytes. `s.len()` is the number of bytes, and
`s[i]` is the `i`-th byte. That's the same view Rust's `as_bytes()` gives
you, and it's precise enough for most text processing, as long as you're
working with ASCII characters like spaces and letters.

How many words are in a string? A word is a stretch of non-space characters.
Counting them directly means tracking whether you're "inside" a word as you
go. But you can also *recognize* where words start: a non-space byte that is
either the first byte or comes right after a space. The number of words is
the number of word starts:

```rust
djinn! {
    pub fn word_count(s: &str) -> n: usize {
        n == (0..s.len())
            .filter(|i| s[i] != b' ' && (i == 0 || s[i - 1] == b' '))
            .map(|i| 1)
            .sum();
    }
}
```

`b' '` is the byte value of a space. (`i == 0 || s[i - 1] == b' '` is safe
even for `i == 0`: the right side only needs to make sense when the left side
is false.)

Producing a string works the same way. This one changes ASCII letters to
upper case and keeps every other byte:

```rust
djinn! {
    pub fn shout(s: &str) -> r: String {
        r.len() == s.len();
        for i in 0..s.len() {
            if b'a' <= s[i] && s[i] <= b'z' { r[i] == s[i] - 32; } else { r[i] == s[i]; }
        }
    }
}
```

Both pass the smoke-test, and neither says anything about loops, iterators
or buffers.

**Takeaway: think of text as bytes, and describe what you'd look for.**

## 9. Bits, and wrapping on purpose

Bit manipulation is famously easy to get wrong, and specifications for it are
often surprisingly short. Here's reversing the bits of a byte:

```rust
djinn! {
    pub fn reverse_bits(x: u8) -> r: u8 {
        for i in 0..8 {
            (r >> i) % 2 == (x >> (7 - i)) % 2;   // bit i of r is bit 7 - i of x
        }
    }
}
```

`(r >> i) % 2` is bit number `i` of `r`. In a specification, shifts are
plain math: `a >> n` is `a` divided by 2ⁿ, `a << n` is `a` times 2ⁿ. No bits
ever fall off the end.

That last point matters when you *want* bits to fall off. Hash functions and
checksums rely on arithmetic that wraps around. Here's one step of the
FNV-1a hash, written the way you'd write it in C:

```rust
djinn! {
    pub fn fnv_step(h: u32, b: u8) -> r: u32 {
        r == (h ^ b) * 16777619;
    }
}
```

The smoke-test objects:

```
existence   NO OUTPUT FOR SOME INPUT: h = 411, b = 101
```

Of course: math doesn't wrap, so the product is usually far too big for a
`u32`. To wrap around, say so. Either keep the last 32 bits yourself, or use
Rust's `wrapping_` methods, which djinn knows:

```rust
djinn! {
    pub fn fnv_step(h: u32, b: u8) -> r: u32 {
        r == ((h ^ b) * 16777619) % 2.pow(32);
        // or: r == ((h ^ b) as u32).wrapping_mul(16777619);
    }
}
```

(The smoke-test may say `INCONCLUSIVE` here: large multiplications are hard
for it. A function whose whole body is `r == …` can't be ambiguous anyway.)

**Takeaway: bits are numbers, and wrapping has to be made explicit.**

## Where to go from here

When you're ready for more,
[Intermediate Djinn](intermediate/index.md) covers more of the language,
and [Advanced Examples](advanced/index.md)
puts it all together in larger specifications. The [language
reference](reference.md) lists everything the language can do in one table.
