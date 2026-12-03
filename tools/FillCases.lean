import Tribrach.Conform

/-!
Writes and checks `tests/conformance/fill.json` (`tribrach.fill-cases.v1`):
neutral fills over one `items` table and what each does to named rows, as
`Tribrach.Conform` computes it. An instrument or store that evaluates
`Expr` and table checks must reach the same outcomes; a store does it by
inserting each row into the old table, running the fill, and checking the
new table's rules.

* `lake env lean --run tools/FillCases.lean` checks the committed file;
* `lake env lean --run tools/FillCases.lean write` rewrites it.

Between them the sets use every `Expr` constructor, `null` from a missing
column, division by zero, and truncation toward zero on negatives.
-/

open Lean Tribrach Schema Table

def path : System.FilePath := "tests/conformance/fill.json"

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
  { id := "no-divisor", about := "an optional half = a / 0, which is null"
    old, new := tableOf [opt "half" (.int)]
    fill := { col := "half", expr := .div (.col "a") 0 }
    cases := [{ id := "any", about := "division by zero gives null, not an error", row := row "d1" 8 none, expect := .accepts }] }]

def file : Json := fillCasesFile
  "Fills and what each does to named rows: whether the old table accepts the row and which of its checks fail, the expression's value, and whether the new table accepts the filled row and which of its checks fail. An expression's value is null when a column it reads is null or not an integer, or when it divides by zero; division truncates toward zero. Written by tools/FillCases.lean."
  none sets

def main (args : List String) : IO UInt32 := do
  let ps := fillSetsProblems sets
  if !ps.isEmpty then
    for p in ps do IO.eprintln s!"problem: {p}"
    return 1
  let text := file.pretty ++ "\n"
  let n := (sets.map (·.cases.length)).foldl (· + ·) 0
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {n} cases"
    return 0
  let current ← IO.FS.readFile path
  if current == text then
    IO.println s!"ok   {path}: {n} cases match Tribrach.Conform"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/FillCases.lean write`"
  return 1
