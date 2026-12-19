# Advanced Examples

The earlier chapters introduced djinn one idea at a time. This one puts the
ideas together. Each page builds a slightly larger specification and shows a
way of structuring it that you'll keep coming back to:

- **[One model, many questions](graph.md)**: describe a domain once, as
  relations, and then ask several different questions about it.
- **[Several results from one relation](several-results.md)**: compute
  something once and let different functions return different parts of it.
- **[A canonical encoding](canonical.md)**: when many encodings would be
  correct, pin down exactly one, using nothing but the decoder.
- **[Operations and invariants](ledger.md)**: specify operations on a piece
  of state, and prove a property that every operation keeps.

A word on the smoke-test: these examples use structs, lists of lists and
quantifiers over whole lists, and the smoke-test can't check most of that
yet. It'll report `unsupported`, and you're back to reasoning carefully
yourself (and letting the proofs have the last word). Each page says why its
specification has exactly one answer.
