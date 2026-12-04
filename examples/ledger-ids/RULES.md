# Rule cards

Generated from the model. Don't edit by hand: CI fails if this page is out of date.

Every example below was found by search. The search tries all 3 states
that can be reached in up to 2 actions, and every action on each one.
"Checked" means true in all of those cases, not proved for every possible state.

## 1. Posting

A posting writes an entry with the next id.

Checked on 3 situations; the model follows the rule in every one.

It can say no: ids none, next 1 then `post` must not give ids none, next 1.
It catches 1 of the 2 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| ids none, next 1 | `post` | ids 1, next 2 |
| ids 1, next 2 | `post` | ids 1, 2, next 3 |
| ids 1, 2, next 3 | `post` | ids 1, 2, 3, next 4 |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| a posting skips an id | ids none, next 1 | `post` | ids 2, next 3 |

## 2. Rejecting

A rejected posting writes nothing and uses no id.

Checked on 3 situations; the model follows the rule in every one.

It can say no: ids none, next 1 then `reject` must not give ids none, next 2.
It catches 1 of the 2 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| ids none, next 1 | `reject` | ids none, next 1 |
| ids 1, next 2 | `reject` | ids 1, next 2 |
| ids 1, 2, next 3 | `reject` | ids 1, 2, next 3 |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| a rejection burns an id | ids none, next 1 | `reject` | ids none, next 2 |

## Bugs these rules would miss

The search tried 2 realistic bugs against every rule.

Every one is caught by at least one rule.

## Findings

Scope: 6 situations (every state reachable in up to 2 actions, times
every action) and 5 possible outcomes. Model violations, rules that
never apply and rules that never say no fail the build. Coverage findings don't: they
describe the list of known bugs, not the rule.

None: every rule applies, can say no, and catches at least one known bug.

## Running at the same time

Every reachable state, with two operations started together and every
interleaving of their steps. Each distinct situation is visited once, so each trace is
a shortest one, and a "no" is complete within that bound.

### Sequence

Searched 3 start states and 3 choices of operations; 141 situations visited.

- **`post`, `post` together breaks "ids never skip".** From ids none, next 1:

  1. `post` (1): takes the next id
  2. `post` (2): takes the next id
  3. `post` (2): inserts entry 2 and commits

  Ends in ids 2, next 3.

- **`post`, `reject` together breaks "ids never skip".** From ids none, next 1:

  1. `reject` (2): takes the next id
  2. `post` (1): takes the next id
  3. `post` (1): inserts entry 2 and commits

  Ends in ids 2, next 3.

- **`reject`, `reject` together ends in a state no one-at-a-time order gives.** From ids none, next 1:

  1. `reject` (1): takes the next id
  2. `reject` (1): fails its check and rolls back, holding id 1
  3. `reject` (1): done (finished)
  4. `reject` (2): takes the next id
  5. `reject` (2): fails its check and rolls back, holding id 2
  6. `reject` (2): done (finished)

  Ends in ids none, next 3.

### Locked counter

Searched 3 start states and 3 choices of operations; 135 situations visited.

**No race.** No interleaving breaks an invariant, and every one ends where some one-at-a-time order would.
