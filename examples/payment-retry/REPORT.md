# Verification report: retried payment

Overall: **refuted** (the weakest claim decides). 2 checked, 1 refuted.

## Rules

| Evidence | Claim | Source |
| --- | --- | --- |
| CHECKED | A request charges the card once; a retry with the same key gets that charge back. | rule cards (2 situations, up to 2 actions) |

## Running at the same time

| Evidence | Claim | Source |
| --- | --- | --- |
| REFUTED | Check then insert: no race between concurrent operations | interleaving search (2 start states, 2 operations at once) |
| CHECKED | Unique key: no race between concurrent operations | interleaving search (2 start states, 2 operations at once, 31 situations) |

**Check then insert: no race between concurrent operations**: counterexample

1. start from no charge for the key
1. first `charge`: looks the key up
1. second `charge`: looks the key up
1. first `charge`: finds none, charges the card and inserts the charge
1. second `charge`: finds none, charges the card and inserts the charge
1. ends in 2 charges for the key: breaks "one key is charged at most once"

Fix: Give the charge's key a unique index and claim the key first (INSERT … ON CONFLICT DO NOTHING), so a second copy of the request waits for the first one's commit and then returns its charge.

Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).
