# A ledger whose ids skip

Exact reproduction with `Tribrach.Interleave`. A ledger numbers its entries
1, 2, 3, … and a posting can be rejected (its balance check fails), in which
case nothing is written. The rule: ids never skip.

- **Sequence** (the bug): a posting takes its id from a sequence, then
  inserts and commits, or rolls back when rejected. Sequences don't roll
  back, so a rejected posting burns its id. The search finds the shortest
  trace; `Ledger.lean` also checks that it skips with no concurrency at all,
  a rejection then a posting.
- **Locked counter** (the fix): the id comes from a counter row updated in
  the posting's transaction. A rollback gives the id back, and a second
  posting waits for the lock (`Steps.waits`). The search finds no skip.

[REPRO.md](REPRO.md) tells it as a bug story, generated from the search
(`lake exe repro`). tribrach-data turns the trace into a PostgreSQL run plan
(`stores/postgres/plans/ledger.json`): the sequence must lose id 1, and the
locked counter's posting must block until the rollback, then take id 1, on
PostgreSQL 13 to 17.

```sh
lake build
lake exe cards            # the rule cards and the interleaving search (RULES.md)
lake exe report           # the verification report (REPORT.md); --json for tribrach.evidence.v1
lake exe repro            # the bug story (REPRO.md)
```

`check.sh` fails if a page is out of date, if the sequence stops showing the
skip, or if the locked counter starts showing one.
