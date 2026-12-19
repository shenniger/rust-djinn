# Several results from one relation

Some computations produce more than one thing. Splitting a file path gives
you a directory *and* a file name. Parsing a header gives you a version, a
type and a length. You'd like to say once how those parts are found, and then
hand out whichever part each caller needs.

The trick: give the relation a struct as its output.

## Splitting a path

```rust
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathParts { pub dir: Vec<u8>, pub name: Vec<u8> }

djinn! {
    #[requires(b'/' in path)]
    pub rel split(path: &[u8]) -> parts: PathParts {
        path.len() == parts.dir.len() + 1 + parts.name.len();
        path[..parts.dir.len()] == parts.dir;      // the directory,
        path[parts.dir.len()] == b'/';             // a slash,
        path[parts.dir.len() + 1..] == parts.name; // and the name,
        b'/' not in parts.name;                    // which has no slash in it
    }
}
```

Read it as a picture: the path is the directory, then a slash, then the
name. The last line decides *which* slash: since the name may not contain
one, it must be the last. So for `a/b/c`, the directory is `a/b` and the
name is `c`, and there's no other way to split it.

## Three functions, one definition

Now each function picks the part it wants:

```rust
djinn! {
    #[requires(b'/' in path)]
    pub fn dirname(path: &[u8]) -> d: Vec<u8> {
        exists p: PathParts { split(path) == p; d == p.dir; }
    }

    #[requires(b'/' in path)]
    pub fn basename(path: &[u8]) -> n: Vec<u8> {
        exists p: PathParts { split(path) == p; n == p.name; }
    }

    #[requires(b'/' in path)]
    pub fn split_path(path: &[u8]) -> p: PathParts {
        split(path) == p;
    }
}
```

The pattern `exists p: PathParts { split(path) == p; … }` reads: "take the
split of `path`, call it `p`, and then…". It's how you get at the fields of a
relation's result.

`dirname` and `basename` can never disagree about where the split is,
because there's only one definition of it. And `split_path` returns both
parts at once, for the callers that need both, which also means the agent
can compute them with a single scan.

## Where else this helps

This shape fits anything that decodes into several pieces: a header with
several fields, a date split into year, month and day, a number split into
quotient and remainder. Whenever you catch yourself writing the same "find
the position of…" logic in two functions, that's the sign to pull it out into
one relation with a struct as its output.
