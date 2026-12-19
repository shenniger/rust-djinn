# Things to keep in mind

## Correctness is safe. Everything else is up to you.

The optimizer can only change the implementation and its proofs. Your
specification stays exactly as it is, and every version has to pass the full
verification before it's even timed. So no matter what the agent tries, the
accepted code computes what your specification says.

What the optimizer *doesn't* promise is that the code is faster for *you*.
It's faster on your benchmark, on the machine where it was measured. The
rest of this page is about closing that gap.

## Noise: is it really faster?

Every measurement has some noise. If a round comes out 2% faster, that might
be real, or it might be a lucky moment for your CPU. djinn defends against
this:

- A round has to be at least **3% faster** to count (change it with
  `--threshold`).
- If the measurements are noisier than that, the bar goes up to match the
  noise.
- If a result is borderline, djinn measures again, longer.

You can help by:

- **Keeping the machine quiet.** No big compiles or videos while it measures.
- **Measuring longer.** `--min-time 30` times each point for 30 seconds
  instead of 5.
- **Measuring one point at a time.** `--jobs 1`. By default djinn measures up
  to four points at once, and they can slow each other down.
- **Using [benchyard](benchyard.md)**, which deals with all of this for you.

When we optimized gzip on a laptop, timing several points at once or for
short stretches gave 2–7% noise and rejected perfectly good rounds.
`--jobs 1 --min-time 30` fixed that.

## Overfitting: faster on the benchmark, but not in real life

The agent is good at finding whatever makes the benchmark faster. If your
benchmark only uses inputs of length 100, it may learn tricks that only pay
off at length 100. Three defenses:

- **Varied benchmarks.** Several sizes, several kinds of data. See
  [Writing good benchmarks](benchmarks.md).
- **A held-out benchmark**, which the optimizer never sees. If it doesn't
  improve along with the main one, something's off.
- **Several kinds of machine.** A trick that helps on one CPU can hurt on
  another. [benchyard](benchyard.md) can measure on different Intel and AMD machines
  at once. An easy way to get these machines is through AWS or a similar service.

## Cost

Each round is an agent session, and those cost money: anywhere from a few
cents to several dollars per round, depending on the agent and how hard your
code is. Two options keep it in check:

- `--cycles N` stops after `N` rounds.
- `--limit USD` stops when the total cost reaches about `USD` dollars.

Both count everything you've ever run on this crate. Restarting doesn't reset
them, so you can't overspend by accident.

Which agent should you use? In our runs, Codex rounds took minutes and cost
little. Claude rounds often took most of an hour and cost more, but sometimes
found bigger wins. Many runs alternate between the two.

## Give the agent room

The more your specification leaves open, the more the agent can optimize.
Two things that help:

- **Don't over-specify.** Say what the answer is, not how to get it. Every
  detail you add about *how* is a detail the agent can't change.
- **Consider `any`, sparingly.** If you genuinely don't care which of several
  answers you get, `any` lets the agent pick the cheapest one to compute.
  The gzip example does this: the compressed output can be any valid gzip
  stream, so the agent decides how hard each compression level tries. But
  the `where` clause of an `any` is your *only* guarantee about the choice,
  so functions that use it (marked `#[weakly_specified]`) deserve either their
  own benchmark (e.g. compression ratio) or a careful
  read by a human. See [Any](../intermediate/any.md).

## What the agent learns from earlier rounds

After each round, djinn writes a short **post-mortem**: what was tried, how
it measured, why it was kept or thrown away. Later rounds read these, so the
agent doesn't repeat failed ideas. Agents can also leave little helper
scripts behind for later rounds.

For long runs, `--ideator-agent claude` adds an *ideator*: every few rounds
(or when progress stalls), a separate agent looks at the history and
suggests fresh directions.

## A note on timing attacks

A specification says *what* is computed, never *how long it takes*. The
optimizer will happily make code faster for some inputs than for others.
That's fine for almost everything, but it means djinn is not a good fit for
cryptographic code that is prone to timing side-channel attacks.
