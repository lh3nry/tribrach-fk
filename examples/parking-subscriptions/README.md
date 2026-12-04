# A monthly parking subscription, billed through a bank

A parking company sells a monthly agreement. Each month the subscriptions
service renews it by asking the customer's bank to charge the card on file
(`billing.charge`). The customer can cancel, or withdraw consent to card
charges, at any time; a declined card starts a grace period.

The rules (`Subscription.lean`):

| Rule | Contract | Checked by |
| --- | --- | --- |
| One renewal, at most one charge | `subscriptions.renew` | cards and the interleaving search |
| Never charged after cancelling | `subscriptions.cancel` | cards and the interleaving search |
| Never charged without consent | | cards and the interleaving search |
| A failed charge never grants a paid month | | cards (the seeded bug "a declined card grants the month") |

[RULES.md](RULES.md) shows each rule with allowed and forbidden examples
and the four seeded bugs it catches. The interleaving search then runs
renewals, cancellations, withdrawals and declines two at a time:

- **Read then charge** (the bug): the renewal reads the agreement, then
  charges and records it. The search finds a shortest trace for each of the
  first three rules: a retried renewal charges twice, a cancellation or a
  withdrawal of consent lands between the read and the charge.
- **Locked agreement** (the fix, `billing.charge`): the renewal holds the
  agreement row from its read to its commit, and charges with the renewal
  id as the bank's idempotency key. Everything else waits. No race.

Each race has a bug story in [repros/](repros), generated from the search:
[double-charge.md](repros/double-charge.md),
[charge-after-cancel.md](repros/charge-after-cancel.md) and
[charge-without-consent.md](repros/charge-without-consent.md).
[REPORT.md](REPORT.md) is the evidence: the read-then-charge claim refuted
with the fix, the locked agreement checked.

```sh
lake build
lake exe cards            # the rule cards and the interleaving search (RULES.md)
lake exe report           # the verification report (REPORT.md); --json for tribrach.evidence.v1
lake exe repro            # the bug stories (repros/)
```

## The bank's side on the wire

`Billing.lean` is the `billing.charge` contract: the bank's answer as a Lean
function, proofs of its rules, and the wire mapping. Compiling it writes
[exported/](exported):

| File | For |
| --- | --- |
| `schemas/billing.charge.v1.{request,response}.json` | JSON Schemas, for generating DTOs |
| `exchanges/billing.charge.v1.json` | 16 requests with what the bank knew (`given`) and its answer, for a bank to replay against its handler |
| `verdicts/billing.charge.v1.{request,response}.json` | mutated messages and whether each is valid, for checking a decoder |
| `kernels/billing.charge.decide.json` | the decision as a proved kernel, for printing as host code (below) |

The request carries a `renewalId`, one per agreement and month, as the
idempotency key. Proved in `Billing.lean`:

- the same request again gets the first answer and charges nothing
  (`retry_returns_first`); a `renewalId` reused for another request is
  refused (`reuse_refused`);
- with consent withdrawn or the agreement cancelled, nothing new is charged
  (`no_new_charge_without_mandate`);
- a declined card is no charge (`declined_is_no_charge`);
- each request charges at most once (`charges_at_most_one_more`).

The expected failure: a bank that skips the `renewalId` lookup gets
`retry-returns-first-charge`, `renewal-id-reused` and `retry-after-cancel`
wrong (a `#guard` in `Billing.lean` keeps that list exact).

## The decision as code

`BillingKernel.lean` splits `charge` into the lookup (the bank's shell: a
query under a lock) and the decision, and proves the split
(`charge_is_lookup_then_decide`). It writes the decision as a
`Tribrach.Kernel` expression and proves it means the same as `decide` for
every bank, earlier request and request (`body_is_decide`). Compiling it
writes `exported/kernels/billing.charge.decide.json`
(`tribrach.kernel.v1`): the types, the expression and 72 cases (every
mandate and card answer, against no earlier request, an earlier identical
one with each kind of answer, and an earlier one differing in each field).
An instrument prints it as host code and replays the cases, so a bank can
run proved decision code inside its own lookup and lock.

The export also says how to call it (`shell`): lock the renewal id, read
the earlier request, decide, record the answer, unlock. An interleaving
search on the real `decide` backs that order: two copies of a request that
look up, then decide, both find no earlier request and charge twice; with
the renewal id locked from before the lookup until after the record, there
is no race (`lockedRenewal`). An instrument checks the order in the bank's
code at build time.

The expected failures (`#guard`s keep the counts exact): a kernel that
skips the lookup disagrees with 61 of the 72 cases, and one that compares
only the amount answers a reused renewal id with the earlier charge in 24.

## Checks

`check.sh` fails if a page or an exported file is out of date, if read then
charge stops showing a race, if the locked agreement starts showing one, or
if a JSON Schema validator disagrees with Lean on a mutated message or an
exchange.

This example is self-contained: it depends only on Tribrach's library, and
nothing in core imports it, so it can move to its own repo. A project that
implements the bank's side of `billing.charge` pins it and replays
`exported/exchanges/billing.charge.v1.json`.
