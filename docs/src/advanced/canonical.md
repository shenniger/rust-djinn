# A canonical encoding

Many formats allow several encodings of the same data. A decompressor reads
all of them, but a compressor has to produce *one*. If you want your encoder
to be a regular, fully specified djinn function (and you usually do), you
need to say which one. This page shows how to do that with nothing but the
decoder.

## Run-length encoding

A run-length encoding stores a byte string as a list of runs: "three `a`s,
then one `b`, then two `a`s". Each run is a byte and a count up to 255.

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run { pub byte: u8, pub count: u8 }
```

## The decoder defines the format

What a list of runs *means* is easiest to say recursively: the last run's
bytes, appended to whatever the runs before it mean.

```rust
djinn! {
    #[decreases(runs.len())]
    pub rel decode(runs: &[Run]) -> s: Vec<u8> {
        if runs.is_empty() {
            s.is_empty();
        } else {
            exists p: Vec<u8> {
                decode(runs[..runs.len() - 1]) == p;              // the earlier runs mean p,
                s.len() == p.len() + runs[runs.len() - 1].count;  // s is p plus the last run,
                s[..p.len()] == p;
                for k in p.len()..s.len() { s[k] == runs[runs.len() - 1].byte; }
            }
        }
    }

    pub fn rle_decode(runs: &[Run]) -> s: Vec<u8> {
        decode(runs) == s;
    }
}
```

`rle_decode` turns the definition into a function you can call from Rust.

## The encoder: decodes back, and is canonical

The first idea for an encoder is the one from [Djinn by
Example](../by-example.md#6-a-parser-for-free): "whatever decodes back to the
input".

```rust
pub fn rle_encode(s: &[u8]) -> runs: Vec<Run> {
    decode(runs) == s;
}
```

That's correct, but it's ambiguous: `aaa` could be one run of three, or three
runs of one, or a run of zero `b`s followed by three `a`s. So we add rules
that leave exactly one encoding, the *canonical* one:

```rust
djinn! {
    pub fn rle_encode(s: &[u8]) -> runs: Vec<Run> {
        decode(runs) == s;
        for i in 0..runs.len() { runs[i].count >= 1; }     // no empty runs
        for i in 1..runs.len() {                            // and no run that could have been longer
            runs[i - 1].byte != runs[i].byte || runs[i - 1].count == 255;
        }
    }
}
```

Two neighboring runs may only have the same byte if the first one is full
(255). So a stretch of 300 `a`s must be encoded as 255 then 45, never 45 then
255 and never 100, 100, 100. Every byte string now has exactly one encoding.

## Why this is nice

The encoder's specification doesn't describe an encoding algorithm at all.
It says: "decodes back to the input, and looks like *this*." The agent finds
the algorithm (a single scan, in this case), and proves it produces exactly
that.

The same pattern works for formats much more complicated than this one. The
LZ77 example in the checkout specifies an encoder as "the shortest encoding
that decodes back to the input, and among those, the one that prefers long,
near matches", which is a lot easier to state than to implement.
