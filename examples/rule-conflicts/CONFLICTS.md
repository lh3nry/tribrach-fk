# Rule conflicts: refunds as written

Generated from the rules by `Tribrach.Conflicts`. Don't edit by hand: CI fails if it is out of date.

Checked every pair of the 3 rules in 32 situations (every state reachable in up to 3 actions, times every action), against 9 possible outcomes.

**1 conflict.**

## Refund window vs No refunds after settlement

- **Refund window:** A refund asked for within 30 minutes of paying is granted.
- **No refunds after settlement:** Once a payment is settled, it is never refunded.

**Where they clash:** nothing paid, then `pay`, `settle` reaches paid, inside the refund window, settled. Then `refund`: both rules apply, and no outcome satisfies both.
