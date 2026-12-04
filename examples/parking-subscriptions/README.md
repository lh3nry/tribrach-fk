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

## Checks

`check.sh` fails if a page or an exported file is out of date, if read then
charge stops showing a race, if the locked agreement starts showing one, or
if a JSON Schema validator disagrees with Lean on a mutated message or an
exchange.

This example is self-contained: it depends only on Tribrach's library, and
nothing in core imports it, so it can move to its own repo. A project that
implements the bank's side of `billing.charge` pins it and replays
`exported/exchanges/billing.charge.v1.json`.
