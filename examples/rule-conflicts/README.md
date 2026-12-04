# Rules that can't both hold

Two teams each write a reasonable rule for parking refunds:

- **Refund window** (support): a refund asked for within 30 minutes of
  paying is granted.
- **No refunds after settlement** (finance): once a payment is settled, it
  is never refunded.

A settlement batch can run inside the refund window, and then a refund
request falls under both rules. No outcome satisfies both, so no code can
be right. `Tribrach.Conflicts` finds this from the rules alone, before any
code exists: for every reachable state and operation where two rules apply,
it asks whether some possible outcome satisfies both, and reports the pair
that can't with the shortest way to get there.

[CONFLICTS.md](CONFLICTS.md) is the report for the rules as written: one
conflict, reached by `pay` then `settle`, then `refund`.
[FIXED.md](FIXED.md) is the report once finance's rule says how a settled
payment is refunded ("never reversed; a refund of it is issued as a
credit"): no conflict.

```sh
lake build
lake exe conflicts written --expect-conflict   # the conflict (CONFLICTS.md)
lake exe conflicts fixed                        # no conflict (FIXED.md)
```

`check.sh` keeps both pages current, fails if the written rules stop
conflicting (they are kept as a negative example), and checks that without
`--expect-conflict` they fail the build. `Refunds.lean` also pins down which
pair clashes.

The check reads the rules, the operations and the states they reach. It
doesn't use what the model's own step does in the conflicting case, so it
works while the rules are still being agreed. Once they are, the rule cards
(`examples/rule-cards`) check that a model follows them.
