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

## From a spec

[SPEC.md](SPEC.md) is the feature spec the rules were written from:
acceptance scenarios and numbered requirements. Each rule names the
requirements it states with the stamp of their text
(`req "FR-002" "06232a50d644f548"`, from `Tribrach.Spec`), and `SC-001`, a
speed target, is declared not a rule. [SPEC-CHECK.md](SPEC-CHECK.md) shows
each requirement with its rules, their examples and review status.

```sh
lake exe cards --spec SPEC.md --review rules.reviews.json   # the page
lake exe cards --spec SPEC.md --require-current             # exit 1 on drift
lake exe cards --spec SPEC.edited.md --require-current      # fails: FR-002 changed
```

[SPEC.edited.md](SPEC.edited.md) is the negative example: someone changed
FR-002 to "add the customer to a waiting list" and didn't touch the rule,
so FR-002 is reported as changed since its rule was written (`TR0721`)
with the new stamp to record once the rule is read again.

`lake exe report` (`Report.lean`) gives a claim per rule and, with
`Evidence.ofSpec`, a claim per requirement. Editing FR-002 without its rule
drops its claim from checked to unknown, so `actions/pr-check` fails the
pull request and says which stamp to record once the rule is read again;
its `cards` input adds this page to the comment.

`check.sh` fails if [RULES.md](RULES.md) or [REVIEW.md](REVIEW.md) is out
of date, if `--require-approved` passes while two rules aren't approved, or
if the spec check passes on `SPEC.edited.md` or fails on `SPEC.md`. For a larger
example with fixtures for every finding, see
[feedback-triage](../feedback-triage).
