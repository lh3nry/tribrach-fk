# Rule cards for a two-seat booking

The smallest use of `Tribrach.Cards`. `Seats.lean` holds only what the
project owns: a two-seat model, three rules, three seeded bugs and one
question. The library searches every state reachable from "no seats taken",
builds a card per rule with allowed and forbidden examples, reports findings
and answers the question with a tabled search.

```sh
lake build
lake exe cards                    # print the page
lake exe cards --write RULES.md   # regenerate RULES.md
lake exe cards --json             # the same, as tribrach.cards.v1 JSON
```

## Review without Lean

[REVIEW.md](REVIEW.md) is the page a product owner or support lead reads:
each rule as one sentence with the examples the search found, and its
review status. Reviews live in [rules.reviews.json](rules.reviews.json)
(`tribrach.rule-reviews.v1`, `schema/rule-reviews.schema.json`). Each names
the card's stamp, a hash of the sentence and examples the reviewer saw, so
when the model changes what a card shows, its approval goes stale. Here
"Booking" is approved, "Booking when full" was approved at an older stamp
and needs a new look, and "Cancelling" has new wording proposed, which
means the rule has to change.

```sh
lake exe cards --review rules.reviews.json                      # the review page
lake exe cards --review rules.reviews.json --write REVIEW.md    # regenerate it
lake exe cards --review rules.reviews.json --json               # statuses and stamps
lake exe cards --review rules.reviews.json --require-approved   # exit 1 unless every rule is approved
```

`check.sh` fails if [RULES.md](RULES.md) or [REVIEW.md](REVIEW.md) is out
of date, or if `--require-approved` passes while two rules aren't approved. For a larger
example with fixtures for every finding, see
[feedback-triage](../feedback-triage).
