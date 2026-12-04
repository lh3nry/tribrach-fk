# Rule cards

Generated from the model. Don't edit by hand: CI fails if this page is out of date.

Every example below was found by search. The search tries all 10 states
that can be reached in up to 2 actions, and every action on each one.
"Checked" means true in all of those cases, not proved for every possible state.

## 1. Renewing

A renewal of an active agreement with consent charges once and grants the month; any other renewal changes nothing.

Checked on 10 situations; the model follows the rule in every one.

It can say no: active, not charged then `renew` must not give active, not charged.
It catches 3 of the 4 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| active, not charged | `renew` | active, charged once, month granted |
| cancelled, charged once, month granted | `renew` | cancelled, charged once, month granted |
| cancelled, consent withdrawn, not charged | `renew` | cancelled, consent withdrawn, not charged |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| a retried renewal charges again | active, charged once, month granted | `renew` | active, charged 2 times, month granted |
| a renewal ignores cancellation | cancelled, not charged | `renew` | cancelled, charged once, month granted |
| a renewal ignores withdrawn consent | active, consent withdrawn, not charged | `renew` | active, consent withdrawn, charged once, month granted |

## 2. Declined card

A declined card starts the grace period and never grants the month.

Checked on 10 situations; the model follows the rule in every one.

It can say no: active, not charged then `decline` must not give active, not charged.
It catches 1 of the 4 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| active, not charged | `decline` | active, not charged, in grace |
| cancelled, charged once, month granted | `decline` | cancelled, charged once, month granted |
| cancelled, consent withdrawn, not charged | `decline` | cancelled, consent withdrawn, not charged |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| a declined card grants the month | active, not charged | `decline` | active, not charged, month granted, in grace |

## 3. Cancelling

Cancelling ends the agreement and charges nothing.

Checked on 10 situations; the model follows the rule in every one.

It can say no: active, not charged then `cancel` must not give active, not charged.
It catches 0 of the 4 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| active, not charged | `cancel` | cancelled, not charged |
| cancelled, charged once, month granted | `cancel` | cancelled, charged once, month granted |
| cancelled, consent withdrawn, not charged | `cancel` | cancelled, consent withdrawn, not charged |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |

## 4. Withdrawing consent

Withdrawing consent stops future charges and charges nothing.

Checked on 10 situations; the model follows the rule in every one.

It can say no: active, not charged then `withdraw consent` must not give active, not charged.
It catches 0 of the 4 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| active, not charged | `withdraw consent` | active, consent withdrawn, not charged |
| cancelled, charged once, month granted | `withdraw consent` | cancelled, consent withdrawn, charged once, month granted |
| cancelled, consent withdrawn, not charged | `withdraw consent` | cancelled, consent withdrawn, not charged |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |

## Bugs these rules would miss

The search tried 4 realistic bugs against every rule.

Every one is caught by at least one rule.

## Findings

Scope: 40 situations (every state reachable in up to 2 actions, times
every action) and 7 possible outcomes. Model violations, rules that
never apply and rules that never say no fail the build. Coverage findings don't: they
describe the list of known bugs, not the rule.

- no known bug caught: "Cancelling": none of the 4 known bugs breaks it
- no known bug caught: "Withdrawing consent": none of the 4 known bugs breaks it

## Running at the same time

Every reachable state, with two operations started together and every
interleaving of their steps. Each distinct situation is visited once, so each trace is
a shortest one, and a "no" is complete within that bound.

### Read then charge

Searched 10 start states and 10 choices of operations; 1076 situations visited.

- **`renew`, `cancel` together breaks "never charged after cancelling".** From active, not charged:

  1. `renew` (1): reads the agreement
  2. `cancel` (2): cancels the agreement
  3. `renew` (1): asks the bank to charge, and records the charge

  Ends in cancelled, charged once, month granted.

- **`renew`, `withdraw consent` together breaks "never charged without consent".** From active, not charged:

  1. `renew` (1): reads the agreement
  2. `withdraw consent` (2): withdraws consent
  3. `renew` (1): asks the bank to charge, and records the charge

  Ends in active, consent withdrawn, charged once, month granted.

- **`renew`, `renew` together breaks "one renewal, at most one charge".** From active, not charged:

  1. `renew` (1): reads the agreement
  2. `renew` (2): reads the agreement
  3. `renew` (1): asks the bank to charge, and records the charge
  4. `renew` (2): asks the bank to charge, and records the charge

  Ends in active, charged 2 times, month granted.

### Locked agreement

Searched 10 start states and 10 choices of operations; 1074 situations visited.

**No race.** No interleaving breaks an invariant, and every one ends where some one-at-a-time order would.
