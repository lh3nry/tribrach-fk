<!-- tribrach-evidence-check -->
## Tribrach evidence check

Overall evidence: **checked** on the base, **refuted** here.

1 rule(s) need a look:

### Sequence: no race between concurrent operations

**What changed:** new, refuted.
**Evidence:** interleaving search (4 start states, 3 operations at once).

**Shortest failing case:**

1. start from entries none, consumer at 0 having seen none
2. `append` (1): takes the next number
3. `append` (2): takes the next number
4. `append` (2): inserts entry 2 and commits
5. `read` (3): reads the entries after its cursor
6. `append` (1): inserts entry 1 and commits
7. ends in entries 1, 2, consumer at 2 having seen 2: breaks "the consumer never passes an entry"

**What to do:** Take the number from a counter row updated in the writer's transaction (UPDATE … RETURNING), so the next writer waits for the commit and entries commit in number order.
