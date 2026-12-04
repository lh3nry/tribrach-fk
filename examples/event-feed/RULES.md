# Rule cards

Generated from the model. Don't edit by hand: CI fails if this page is out of date.

Every example below was found by search. The search tries all 4 states
that can be reached in up to 2 actions, and every action on each one.
"Checked" means true in all of those cases, not proved for every possible state.

## 1. Appending

An append commits an entry with the next number.

Checked on 4 situations; the model follows the rule in every one.

It can say no: entries none, consumer at 0 having seen none then `append` must not give entries none, consumer at 0 having seen none.
It catches 1 of the 2 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| entries none, consumer at 0 having seen none | `append` | entries 1, consumer at 0 having seen none |
| entries 1, 2, consumer at 0 having seen none | `append` | entries 1, 2, 3, consumer at 0 having seen none |
| entries 1, consumer at 1 having seen 1 | `append` | entries 1, 2, consumer at 1 having seen 1 |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| an append reuses the last number | entries none, consumer at 0 having seen none | `append` | entries 0, consumer at 0 having seen none |

## 2. Reading

A read delivers every committed entry after the cursor and moves the cursor to the last.

Checked on 4 situations; the model follows the rule in every one.

It can say no: entries none, consumer at 0 having seen none then `read` must not give entries 1, consumer at 0 having seen none.
It catches 1 of the 2 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| entries none, consumer at 0 having seen none | `read` | entries none, consumer at 0 having seen none |
| entries 1, 2, consumer at 0 having seen none | `read` | entries 1, 2, consumer at 2 having seen 1, 2 |
| entries 1, consumer at 1 having seen 1 | `read` | entries 1, consumer at 1 having seen 1 |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| a read moves the cursor without delivering | entries 1, consumer at 0 having seen none | `read` | entries 1, consumer at 1 having seen none |

## Bugs these rules would miss

The search tried 2 realistic bugs against every rule.

Every one is caught by at least one rule.

## Findings

Scope: 8 situations (every state reachable in up to 2 actions, times
every action) and 6 possible outcomes. Model violations, rules that
never apply and rules that never say no fail the build. Coverage findings don't: they
describe the list of known bugs, not the rule.

None: every rule applies, can say no, and catches at least one known bug.

## Running at the same time

Every reachable state, with two to 3 operations started together and every
interleaving of their steps. Each distinct situation is visited once, so each trace is
a shortest one, and a "no" is complete within that bound.

### Sequence

Searched 4 start states and 7 choices of operations; 1348 situations visited.

- **`append`, `append`, `read` together breaks "the consumer never passes an entry".** From entries none, consumer at 0 having seen none:

  1. `append` (1): takes the next number
  2. `append` (2): takes the next number
  3. `append` (2): inserts entry 2 and commits
  4. `read` (3): reads the entries after its cursor
  5. `append` (1): inserts entry 1 and commits

  Ends in entries 1, 2, consumer at 2 having seen 2.

### Locked counter

Searched 4 start states and 7 choices of operations; 1000 situations visited.

**No race.** No interleaving breaks an invariant, and every one ends where some one-at-a-time order would.
