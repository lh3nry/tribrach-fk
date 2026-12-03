import Tribrach.Conform

/-!
# The fill conformance suite

The neutral fills behind `tests/conformance/fill.json`, as a module so that
tools outside core (a data pack turning them into run plans for a real
store, for example) build on the same cases rather than copies.
`tools/FillCases.lean` writes the file from them.

Every set fills a column of one `items` table. Between them the sets use
every `Expr` constructor, `null` from a missing column, division by zero,
and truncation toward zero on negatives, and each case declares whether the
new table must accept or refuse the filled row.
-/

namespace Tribrach
namespace FillSuite

open Lean Tribrach Schema Table

def itemFields : List (String × Ty × Bool) := [
  req "id" (.str (some 1) (some 20)),
  req "a" (.int (some (-1000)) (some 1000)),
  opt "b" (.int (some (-1000)) (some 1000))]

def tableOf (extra : List (String × Ty × Bool)) : Table :=
  match Table.ofObj "items" (itemFields ++ extra) ["id"] with
  | .ok t => t
  | .error _ => { name := "items", columns := [], primaryKey := [], checks := [] }

def old : Table := tableOf []

def row (id : String) (a : Int) (b : Option Int) : Row :=
  [("id", .text id), ("a", .int a)] ++ (b.map fun v => [("b", Value.int v)]).getD []

def sets : List FillSet := [
  { id := "sum", about := "a required total = a + b * 2, between 0 and 100"
    old, new := tableOf [req "total" (.int (some 0) (some 100))]
    fill := { col := "total", expr := .add (.col "a") (.mul (.col "b") (.lit 2)) }
    cases := [
      { id := "in-range", about := "10 + 5 * 2 = 20", row := row "r1" 10 (some 5), expect := .accepts },
      { id := "b-missing", about := "b is null, so the total is null and the new column refuses it", row := row "r2" 10 none, expect := .refuses ["items.total.notNull"] },
      { id := "too-big", about := "90 + 10 * 2 = 110 is over the new range", row := row "r3" 90 (some 10), expect := .refuses ["items.total.range"] },
      { id := "negative", about := "-5 + 0 is under the new range", row := row "r4" (-5) (some 0), expect := .refuses ["items.total.range"] },
      { id := "old-refuses", about := "a = 5000 is already outside the old table's range", row := row "r5" 5000 (some 0), expect := .refuses ["items.a.range", "items.total.range"] }] },
  { id := "per-minute", about := "an optional mins = (a - b) / 60, between -10 and 10, truncating toward zero"
    old, new := tableOf [opt "mins" (.int (some (-10)) (some 10))]
    fill := { col := "mins", expr := .div (.sub (.col "a") (.col "b")) 60 }
    cases := [
      { id := "ninety", about := "90 / 60 truncates to 1", row := row "m1" 90 (some 0), expect := .accepts },
      { id := "minus-ninety", about := "-90 / 60 truncates toward zero to -1, not -2", row := row "m2" (-90) (some 0), expect := .accepts },
      { id := "under-a-minute", about := "59 / 60 is 0", row := row "m3" 59 (some 0), expect := .accepts },
      { id := "too-many", about := "2000 / 60 = 33 is over the new range", row := row "m4" 1000 (some (-1000)), expect := .refuses ["items.mins.range"] },
      { id := "b-missing", about := "b is null, so mins is null, which an optional column accepts", row := row "m5" 90 none, expect := .accepts }] },
  { id := "clamped", about := "a required level = min(5, max(1, a / 100))"
    old, new := tableOf [req "level" (.int (some 1) (some 5))]
    fill := { col := "level", expr := .min (.lit 5) (.max (.lit 1) (.div (.col "a") 100)) }
    cases := [
      { id := "middle", about := "250 / 100 = 2", row := row "c1" 250 none, expect := .accepts },
      { id := "low", about := "-1000 / 100 = -10, raised to 1", row := row "c2" (-1000) none, expect := .accepts },
      { id := "high", about := "1000 / 100 = 10, lowered to 5", row := row "c3" 1000 none, expect := .accepts }] },
  { id := "floor", about := "an optional lo = max(0, b): null when b is null, which a store's GREATEST (skipping nulls) would get wrong"
    old, new := tableOf [opt "lo" (.int (some 0) (some 1000))]
    fill := { col := "lo", expr := .max (.lit 0) (.col "b") }
    cases := [
      { id := "positive", about := "max(0, 7) = 7", row := row "f1" 1 (some 7), expect := .accepts },
      { id := "negative", about := "max(0, -3) = 0", row := row "f2" 1 (some (-3)), expect := .accepts },
      { id := "b-missing", about := "max(0, null) is null, not 0", row := row "f3" 1 none, expect := .accepts }] },
  { id := "no-divisor", about := "an optional half = a / 0, which is null"
    old, new := tableOf [opt "half" (.int)]
    fill := { col := "half", expr := .div (.col "a") 0 }
    cases := [{ id := "any", about := "division by zero gives null, not an error", row := row "d1" 8 none, expect := .accepts }] }]

#guard (fillSetsProblems sets).isEmpty

end FillSuite
end Tribrach
