# One model, many questions

A good specification often starts not with a function, but with a *model*:
a few relations that describe the world your functions live in. Once the
model is there, each function is just a question about it, and questions are
short.

Here the world is a directed graph. We'll describe it as an `n`×`n`
adjacency matrix: `adj[a * n + b]` is `true` if there's an edge from `a` to
`b`.

## The model: walks

The one relation we need says what a *walk* from `a` to `b` is: a list of
nodes that starts at `a`, ends at `b`, and only ever steps along edges.

```rust
djinn! {
    #[requires(adj.len() == n * n && a < n && b < n)]
    pub rel walk(adj: &[bool], n: usize, a: usize, b: usize) -> p: Vec<usize> {
        p.len() >= 1;
        p[0] == a;
        p[p.len() - 1] == b;
        for i in 0..p.len() { p[i] < n; }
        for i in 1..p.len() { adj[p[i - 1] * n + p[i]]; }
    }
}
```

Between most pairs of nodes there are many walks (infinitely many, if
there's a cycle), and between some there are none. That's fine: `walk` is a
`rel`, and a rel may have any number of answers. It's not a function to call,
it's a definition to use.

## Question 1: is there a way to get there?

```rust
djinn! {
    #[requires(adj.len() == n * n && a < n && b < n)]
    pub fn connected(adj: &[bool], n: usize, a: usize, b: usize) -> c: bool {
        c => exists p: Vec<usize> { walk(adj, n, a, b) == p; }
        !c => for p: Vec<usize> { walk(adj, n, a, b) == p => false; }
    }
}
```

The first line: if we answer `true`, there must be a walk. The second line:
if we answer `false`, then *every* list that is a walk leads to `false`, which
is a roundabout but precise way of saying there are none. Exactly one of the
two answers fits any graph, so `connected` is unambiguous.

The agent will probably implement this with a breadth-first or depth-first
search. You never mentioned either.

## Question 2: how far is it?

```rust
djinn! {
    #[requires(adj.len() == n * n && a < n && b < n)]
    pub fn distance(adj: &[bool], n: usize, a: usize, b: usize) -> d: Option<usize> {
        match d {
            Some(k) => {
                exists p: Vec<usize> { walk(adj, n, a, b) == p; p.len() == k + 1; }
                for q: Vec<usize> { walk(adj, n, a, b) == q => q.len() >= k + 1; }
            }
            None => {
                for q: Vec<usize> { walk(adj, n, a, b) == q => false; }
            }
        }
    }
}
```

This is the general recipe for "the best answer": **there is an answer this
good, and no answer is better.** The `exists` says some walk takes `k` steps;
the `for` says no walk takes fewer. Together they leave exactly one possible
`k`. And if there's no walk at all, the answer is `None`.

You'll use this recipe again and again: the shortest, the cheapest, the
fewest coins, the smallest encoding.

## Question 3: is this node unavoidable?

```rust
djinn! {
    // does every walk from a to b pass through x?
    #[requires(adj.len() == n * n && a < n && b < n && x < n)]
    pub fn unavoidable(adj: &[bool], n: usize, a: usize, b: usize, x: usize) -> u: bool {
        u => for q: Vec<usize> { walk(adj, n, a, b) == q => x in q; }
        !u => exists q: Vec<usize> { walk(adj, n, a, b) == q; x not in q; }
    }
}
```

Three functions, three quite different algorithms (search, shortest path,
something like a cut check), and each specification is two or three lines.
That's the payoff of the model: the hard part, saying what a walk is, was done
once.

## Why this works so well

When you write code, every function brings its own loop, its own visited
set, its own edge cases. When you write a specification, every function
brings only its *question*. If you later find a mistake in `walk` (say you
forgot that nodes must be smaller than `n`), you fix it in one place, and
every function that uses it is fixed at once.
