import Tribrach.TableSuite

/-!
Writes and checks `tests/conformance/tables.json`: what a store adapter must
do with the neutral tables and cases in `Tribrach.TableSuite`, as
`Tribrach.Table` does it.

From the repository root:

* `lake env lean --run tools/TableCases.lean` checks the committed file;
* `lake env lean --run tools/TableCases.lean write` rewrites it.

Each table comes from an object type with `Table.ofTy`. For every check
there is a case whose last insert breaks it, and further cases cover primary
and unique keys, foreign keys and each delete rule. Before writing, the tool
also checks in Lean that every row's checks agree with the object type's
own `Ty.check` on the wire object the row stands for, so the table rules
and the wire rules can't drift apart.
-/

open Lean Tribrach Schema Table TableSuite

/-! ## The file -/

def outcomeJson (c : Case) : Json :=
  match runSteps tables c.steps with
  | .inl db => Json.mkObj [("rows", db.toJson)]
  | .inr (k, r) => Json.mkObj [("refused", Json.mkObj [("step", toJson k), ("reason", Json.str r.reason),
      ("detail", Json.str r.detail)])]

def file : Json := Json.mkObj [
  ("format", "tribrach.tables.v1"),
  ("about", "What a store adapter must do: create these tables, run each case's steps against an empty store, and reach the same rows or refuse the same step for the same reason. A check the adapter's store can't enforce is enforced by the app's decoders instead; the outcome must be the same either way. Written by tools/TableCases.lean."),
  ("capabilities", Json.arr (Capability.all.map (Json.str ·.name)).toArray),
  ("tables", Json.arr (tables.map Table.toJson).toArray),
  ("cases", Json.arr (cases.map (fun c => Json.mkObj [("id", Json.str c.id), ("about", Json.str c.about),
    ("steps", Json.arr (c.steps.map Step.toJson).toArray), ("outcome", outcomeJson c)])).toArray)]

def path : System.FilePath := "tests/conformance/tables.json"

def main (args : List String) : IO UInt32 := do
  if !problems.isEmpty then
    for p in problems do IO.eprintln s!"problem: {p}"
    return 1
  let text := file.pretty ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {cases.length} cases"
    return 0
  let current ← IO.FS.readFile path
  if current == text then
    IO.println s!"ok   {path}: {cases.length} cases match Tribrach.Table"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/TableCases.lean write`"
  return 1
