# Verification report: event feed

Overall: **refuted** (the weakest claim decides). 3 checked, 1 refuted.

## Rules

| Evidence | Claim | Source |
| --- | --- | --- |
| CHECKED | An append commits an entry with the next number. | rule cards (4 situations, up to 2 actions) |
| CHECKED | A read delivers every committed entry after the cursor and moves the cursor to the last. | rule cards (4 situations, up to 2 actions) |

## Running at the same time

| Evidence | Claim | Source |
| --- | --- | --- |
| REFUTED | Sequence: no race between concurrent operations | interleaving search (4 start states, 3 operations at once) |
| CHECKED | Locked counter: no race between concurrent operations | interleaving search (4 start states, 3 operations at once, 1000 situations) |

**Sequence: no race between concurrent operations**: counterexample

1. start from entries none, consumer at 0 having seen none
1. first `append`: takes the next number
1. second `append`: takes the next number
1. second `append`: inserts entry 2 and commits
1. `read`: reads the entries after its cursor
1. first `append`: inserts entry 1 and commits
1. ends in entries 1, 2, consumer at 2 having seen 2: breaks "the consumer never passes an entry"

Fix: Take the number from a counter row updated in the writer's transaction (UPDATE … RETURNING), so the next writer waits for the commit and entries commit in number order.

Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).
