# A feed consumer that skips an entry

Exact reproduction with `Tribrach.Interleave`. Writers append numbered
entries to a feed; a consumer reads "everything after my cursor" and moves
its cursor to the last entry it read. The rule: the consumer never passes
an entry it hasn't delivered.

- **Sequence** (the bug): a writer takes a number from a sequence, then
  inserts and commits. The search finds the shortest interleaving that
  breaks the rule: a later number commits first, the consumer reads it and
  moves past the earlier one, which then commits and is never delivered.
  Nothing errors and the table has no gap.
- **Locked counter** (the fix): the number comes from a counter row
  updated in the writer's transaction, so the second writer waits for the
  first to commit (`Steps.waits`). The search finds no race.

[REPRO.md](REPRO.md) tells it as a bug story: the rule, the symptom, the
shortest trace, how to replay it on a real database, and the fix. It is
generated from the search (`lake exe repro`), so it can't drift.
tribrach-data turns the trace into a PostgreSQL run plan
(`stores/postgres/plans/feed.json`): the sequence case must lose the entry
and the locked counter case must block, then deliver it, on PostgreSQL 13
to 17.

```sh
lake build
lake exe cards            # the rule cards and the interleaving search (RULES.md)
lake exe report           # the verification report (REPORT.md); --json for tribrach.evidence.v1
lake exe repro            # the bug story (REPRO.md)
```

[pr/comment.md](pr/comment.md) is what the evidence check
(`.github/workflows/evidence-check.yml`) posts on a pull request that adds
the sequence design to a project that had only the locked counter: the
rule, the shortest failing case, and the fix (`Steps.fix`). `check.sh`
checks the check fails there and the comment is the committed one.

`check.sh` fails if a page is out of date, if the sequence design stops
showing the race, or if the locked counter starts showing one. `Feed.lean`
also checks a counter whose lock is never released: the search reports it
stuck, with every running operation waiting.
