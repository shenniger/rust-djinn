# Operations and invariants

Programs that manage state (a bank, an inventory, a game) are full of rules
that must *always* hold: money is never created out of thin air, stock never
goes negative. With djinn, you can specify the operations, and then prove the
rule once and for all.

## The state and an operation

The state is a list of account balances. The operation is a transfer:

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transfer { pub from: usize, pub to: usize, pub amount: u64 }
```

First, when is a transfer allowed? Both accounts must exist and be
different, the sender must have enough money, and the receiver's balance must
not overflow:

```rust
djinn! {
    pub rel allowed(b: &[u64], t: Transfer) -> ok: bool {
        ok == (t.from < b.len() && t.to < b.len() && t.from != t.to
               && t.amount <= b[t.from] && b[t.to] + t.amount <= u64::MAX);
    }
}
```

Then, what does a transfer do? If it's allowed, money moves from one account
to the other and everything else stays as it was. If not, nothing changes:

```rust
djinn! {
    pub rel apply(b: &[u64], t: Transfer) -> after: Vec<u64> {
        after.len() == b.len();
        if allowed(b, t) {
            for i in 0..b.len() {
                i == t.from => after[i] == b[i] - t.amount;
                i == t.to => after[i] == b[i] + t.amount;
                i != t.from && i != t.to => after[i] == b[i];
            }
        } else {
            for i in 0..b.len() { after[i] == b[i]; }
        }
    }
}
```

## The function: changing the state in place

The function callers actually use updates the balances in place and reports
whether the transfer went through:

```rust
djinn! {
    pub fn transfer(b: &mut Vec<u64>, t: Transfer) -> done: bool {
        done == allowed(old(b), t);
        apply(old(b), t) == b;
    }
}
```

It has two outputs, the returned `done` and the new value of `b`, and the
specification pins down both. `old(b)` is the balances before the call.

## The invariant: money is conserved

Here's the rule we care about. Whatever transfer you apply, the total amount
of money is the same before and after:

```rust
djinn! {
    lemma money_is_conserved {
        for b: Vec<u64>, t: Transfer, after: Vec<u64> {
            apply(b, t) == after => after.iter().sum() == b.iter().sum();
        }
    }
}
```

The agent has to prove this from the definitions. If you'd made a mistake in
`apply` (say, adding `t.amount` to the receiver twice, or forgetting to
subtract it from the sender), the lemma would be false, and you'd find out.

Notice what the lemma does *not* do: it doesn't change what `transfer`
computes, and nothing calls it. It's a guarantee about your design, checked
by a machine. For a system that handles money, it's the sentence you'd want
to show an auditor.

## Growing the model

From here, the model grows naturally. A rel that applies a whole list of
transfers, one after the other, is a short recursive definition (see
[Recursion](../intermediate/recursion.md)). The conservation lemma for one
transfer then extends to any list of them. And new operations (deposits,
withdrawals, fees) each get their own rel, with their own rule about what
happens to the total.
