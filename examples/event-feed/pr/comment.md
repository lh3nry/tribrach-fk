<!-- tribrach-evidence-check -->
## Tribrach evidence check

Overall evidence: was **checked**, now **refuted**.

1 rule needs a look:

### The consumer never passes an entry (when operations run at once)

**Claim:** Sequence: no race between concurrent operations.
**What changed:** new, refuted.
**Evidence:** interleaving search (4 start states, 3 operations at once).

**Shortest failing case:**

1. start from entries none, consumer at 0 having seen none
2. first `append`: takes the next number
3. second `append`: takes the next number
4. second `append`: inserts entry 2 and commits
5. `read`: reads the entries after its cursor
6. first `append`: inserts entry 1 and commits
7. ends in entries 1, 2, consumer at 2 having seen 2: breaks "the consumer never passes an entry"

**What to do:** Take the number from a counter row updated in the writer's transaction (UPDATE … RETURNING), so the next writer waits for the commit and entries commit in number order.
