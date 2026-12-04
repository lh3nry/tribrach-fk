# Verification report: parking subscription

Overall: **refuted** (the weakest claim decides). 5 checked, 1 refuted.

## Rules

| Evidence | Claim | Source |
| --- | --- | --- |
| CHECKED | A renewal of an active agreement with consent charges once and grants the month; any other renewal changes nothing. | rule cards (10 situations, up to 2 actions) |
| CHECKED | A declined card starts the grace period and never grants the month. | rule cards (10 situations, up to 2 actions) |
| CHECKED | Cancelling ends the agreement and charges nothing. | rule cards (10 situations, up to 2 actions) |
| CHECKED | Withdrawing consent stops future charges and charges nothing. | rule cards (10 situations, up to 2 actions) |

## Running at the same time

| Evidence | Claim | Source |
| --- | --- | --- |
| REFUTED | Read then charge: no race between concurrent operations | interleaving search (10 start states, 2 operations at once) |
| CHECKED | Locked agreement: no race between concurrent operations | interleaving search (10 start states, 2 operations at once, 1074 situations) |

**Read then charge: no race between concurrent operations**: counterexample

1. start from active, not charged
1. `renew`: reads the agreement
1. `cancel`: cancels the agreement
1. `renew`: asks the bank to charge, and records the charge
1. ends in cancelled, charged once, month granted: breaks "never charged after cancelling"

Fix: Lock the agreement row while renewing (SELECT … FOR UPDATE, then charge with the renewal id as the bank's idempotency key, then commit), so a retry, a cancellation or a withdrawal of consent waits for the renewal and then sees its charge.

Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).
