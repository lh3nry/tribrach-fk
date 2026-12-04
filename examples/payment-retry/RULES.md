# Rule cards

Generated from the model. Don't edit by hand: CI fails if this page is out of date.

Every example below was found by search. The search tries all 2 states
that can be reached in up to 2 actions, and every action on each one.
"Checked" means true in all of those cases, not proved for every possible state.

## 1. Charging

A request charges the card once; a retry with the same key gets that charge back.

Checked on 2 situations; the model follows the rule in every one.

It can say no: no charge for the key then `charge` must not give no charge for the key.
It catches 2 of the 2 known bugs.

**Allowed.** What the model does:

| Before | Action | After |
| --- | --- | --- |
| no charge for the key | `charge` | one charge for the key |
| one charge for the key | `charge` | one charge for the key |

**Forbidden.** Bugs this rule catches, and what the buggy app would show:

| Bug | Before | Action | Buggy app shows |
| --- | --- | --- | --- |
| a retry charges again | one charge for the key | `charge` | 2 charges for the key |
| a request returns without charging | no charge for the key | `charge` | no charge for the key |

## Bugs these rules would miss

The search tried 2 realistic bugs against every rule.

Every one is caught by at least one rule.

## Findings

Scope: 2 situations (every state reachable in up to 2 actions, times
every action) and 3 possible outcomes. Model violations, rules that
never apply and rules that never say no fail the build. Coverage findings don't: they
describe the list of known bugs, not the rule.

None: every rule applies, can say no, and catches at least one known bug.

## Running at the same time

Every reachable state, with two operations started together and every
interleaving of their steps. Each distinct situation is visited once, so each trace is
a shortest one, and a "no" is complete within that bound.

### Check then insert

Searched 2 start states and 1 choices of operations; 34 situations visited.

- **`charge`, `charge` together breaks "one key is charged at most once".** From no charge for the key:

  1. `charge` (1): looks the key up
  2. `charge` (2): looks the key up
  3. `charge` (1): finds none, charges the card and inserts the charge
  4. `charge` (2): finds none, charges the card and inserts the charge

  Ends in 2 charges for the key.

### Unique key

Searched 2 start states and 1 choices of operations; 31 situations visited.

**No race.** No interleaving breaks an invariant, and every one ends where some one-at-a-time order would.
