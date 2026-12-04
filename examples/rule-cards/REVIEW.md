# Rule review

Generated from the model. Each rule is one sentence and the examples a search found for it.
Approve a rule if the sentence and the examples say what the product should do; otherwise
propose the wording you want. Nothing here needs Lean.

1 approved, 1 need a new look, 1 with new wording requested, 0 not reviewed.

To record a review, add an entry to the reviews file (`tribrach.rule-reviews.v1`) with the rule,
the stamp shown under it, your name and `"verdict": "approved"`, or `"verdict": "edit"` with
`"proposed"`: the sentence you want. A stamp changes whenever the rule's examples or wording do,
so an approval always covers exactly what you saw.

## 1. Booking

> Booking takes one more seat while one is free.

**Approved** by product-owner.

What it allows:

| Before | Action | After |
| --- | --- | --- |
| 0 of 2 taken | `book` | 1 of 2 taken |
| 1 of 2 taken | `book` | 2 of 2 taken |

What it stops:

| Mistake | Before | Action | Would show |
| --- | --- | --- | --- |
| booking takes two seats | 0 of 2 taken | `book` | 2 of 2 taken |

Stamp: `d6466add8589ac2c`

## 2. Booking when full

> Booking when both seats are taken changes nothing.

**Needs a new look.** product-owner approved an earlier version; the examples or wording have changed since.

What it allows:

| Before | Action | After |
| --- | --- | --- |
| 2 of 2 taken | `book` | 2 of 2 taken |

What it stops:

| Mistake | Before | Action | Would show |
| --- | --- | --- | --- |
| booking when full overbooks | 2 of 2 taken | `book` | 3 of 2 taken |

Stamp: `06c4768a664f96dd`

## 3. Cancelling

> Cancelling frees one seat, if any is taken.

**New wording requested** by support-lead. The rule has to change before this card can be approved:

> Cancelling frees the seat the customer booked, and does nothing when no seat is taken.

What it allows:

| Before | Action | After |
| --- | --- | --- |
| 0 of 2 taken | `cancel` | 0 of 2 taken |
| 1 of 2 taken | `cancel` | 0 of 2 taken |
| 2 of 2 taken | `cancel` | 1 of 2 taken |

What it stops:

| Mistake | Before | Action | Would show |
| --- | --- | --- | --- |
| cancelling frees every seat | 2 of 2 taken | `cancel` | 0 of 2 taken |

Stamp: `7250e3a08127f7e9`
