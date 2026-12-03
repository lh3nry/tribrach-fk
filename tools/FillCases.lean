import Tribrach.FillSuite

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

open Lean Tribrach Schema Table FillSuite

def path : System.FilePath := "tests/conformance/fill.json"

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
