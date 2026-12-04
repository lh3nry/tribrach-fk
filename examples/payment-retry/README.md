# A retried payment that charges twice

Exact reproduction with `Tribrach.Interleave`. A client sends "charge this
order" with an idempotency key; the reply is lost, so it sends the same
request again with the same key. The rule: one key is charged at most once,
and a retry gets the earlier charge back.

- **Check then insert** (the bug): the server looks the key up and, if no
  charge has it, charges the card and inserts the charge row. The search
  finds the shortest interleaving that breaks the rule: both copies look
  the key up before either inserts, and the card is charged twice. Run one
  at a time it is fine (`Charge.lean` checks that), which is why it passes
  every ordinary test.
- **Unique key** (the fix): the key has a unique index and the server claims
  it first (`INSERT … ON CONFLICT DO NOTHING`), so the retry's insert waits
  for the first commit (`Steps.waits`), then returns the earlier charge.
  The search finds no race.

[REPRO.md](REPRO.md) tells it as a bug story: the rule, the symptom, the
shortest trace, how to replay it on a real database, and the fix. It is
generated from the search (`lake exe repro`), so it can't drift.
tribrach-data turns the trace into a PostgreSQL run plan
(`stores/postgres/plans/charge.json`): check then insert must end with two
charges, and the unique key's insert must block, then return the first
charge, on PostgreSQL 13 to 17.

```sh
lake build
lake exe cards            # the rule cards and the interleaving search (RULES.md)
lake exe report           # the verification report (REPORT.md); --json for tribrach.evidence.v1
lake exe repro            # the bug story (REPRO.md)
lake exe triage reports.json  # user reports, replayed one at a time and at once
```

## Triage, run at once

`lake exe triage reports.json` triages user reports against this model
(`ChargeTriage.lean`). A one-at-a-time replay only says the double charge
breaks a rule; the second look (`Tribrach.TriageRaces`) runs the report's
operations at once and finds that check then insert reproduces it, with the
shortest trace and the fix:

```
ok   charged-twice: bug, high confidence (code-bug: reproduces when run at once (Check then insert): breaks "one key is charged at most once")
       first `charge`: looks the key up
       second `charge`: looks the key up
       ...
```

A retry that returned the earlier charge stays cannot-reproduce: the race
ends in two charges, not the one the user saw.

`check.sh` fails if a page is out of date, if check then insert stops
showing the race, or if the unique key starts showing one.
