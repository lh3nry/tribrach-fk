# Two people booking the last seat

Interleaving search with `Tribrach.Interleave`. A two-seat venue, where
booking takes a seat and sells a ticket. One at a time the model is fine,
and its rule cards say so. Started together, each booking runs in steps,
and the search tries every interleaving of those steps from every
reachable state:

- **Read, then write** has a race. Two bookings both read "0 taken", and
  both write "1 taken" and sell a ticket: two tickets, one seat. The page
  shows the shortest trace.
- **Conditional write** writes only if the count is still what it read, and
  reads again otherwise. The search finds no race, and that "no" is
  complete for two concurrent operations.

```sh
lake build
lake exe cards                    # print the page
lake exe cards --write RULES.md   # regenerate RULES.md
lake exe cards --json             # the same, with a races field
```

`lake exe report` writes [REPORT.md](REPORT.md), the change's verification
report: the preservation theorem (`proved`), each rule card (`checked`) and
each way of running (`checked`, or `refuted` with the race's trace), with
the weakest claim deciding the overall level. `--json` prints it as
`tribrach.evidence.v1`.

The **Booking** and **Cancelling** cards and the **Conditional write**
variant name contracts (`booking.book`, `booking.cancel`,
`booking.seat-write`), so their claims are keyed by contract id. The race
variant and "Booking when full" name none and keep their section/subject
keys. [evidence/before-contracts.json](evidence/before-contracts.json) is
the report from before the ids were added, and
[evidence/adopt-contracts.diff.json](evidence/adopt-contracts.diff.json) is
`lake exe report diff` from it to today's: three `keyed` entries, nothing
removed or added, and no approval asked.

`check.sh` fails if [RULES.md](RULES.md) or [REPORT.md](REPORT.md) is out of date, or if a variant's
result changes (the race must still be found, and the fix must still hold),
or if the diff from the report before contract ids changes or removes or
adds a claim.
