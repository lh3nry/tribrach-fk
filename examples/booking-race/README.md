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

`check.sh` fails if [RULES.md](RULES.md) is out of date, or if a variant's
result changes (the race must still be found, and the fix must still hold).
