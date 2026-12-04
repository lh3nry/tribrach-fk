# Verification report: ledger ids

Overall: **refuted** (the weakest claim decides). 3 checked, 1 refuted.

## Rules

| Evidence | Claim | Source |
| --- | --- | --- |
| CHECKED | A posting writes an entry with the next id. | rule cards (3 situations, up to 2 actions) |
| CHECKED | A rejected posting writes nothing and uses no id. | rule cards (3 situations, up to 2 actions) |

## Running at the same time

| Evidence | Claim | Source |
| --- | --- | --- |
| REFUTED | Sequence: no race between concurrent operations | interleaving search (3 start states, 2 operations at once) |
| CHECKED | Locked counter: no race between concurrent operations | interleaving search (3 start states, 2 operations at once, 135 situations) |

**Sequence: no race between concurrent operations**: counterexample

1. start from ids none, next 1
1. first `post`: takes the next id
1. second `post`: takes the next id
1. second `post`: inserts entry 2 and commits
1. ends in ids 2, next 3: breaks "ids never skip"

Fix: Take the id from a counter row updated in the posting's transaction (UPDATE … RETURNING), so a rollback gives the id back and the next posting waits for the commit.

Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).
