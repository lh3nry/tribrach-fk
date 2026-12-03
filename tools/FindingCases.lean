import Tribrach.Finding

/-!
Writes and checks `tests/conformance/findings.json`: the verdict rule of
`tribrach.findings.v1` (`Tribrach.Finding.verdictOf`) over every kind and
evidence level, the evidence without the assumptions, sets of assumption
states and counts, plus a neutral findings file and a counts file for one
database with the verdict each finding gets there.

* `lake env lean --run tools/FindingCases.lean` checks the committed file;
* `lake env lean --run tools/FindingCases.lean write` rewrites it.
-/

open Lean (Json toJson)
open Tribrach Evidence Finding

def path : System.FilePath := "tests/conformance/findings.json"

def kinds : List Kind := [.rows, .statement]
def withouts : List Level := [.refuted, .unknown, .proved]
def stateSets : List (List AState) := [[], [.unconfirmed], [.confirmed], [.rejected], [.confirmed, .unconfirmed], [.confirmed, .rejected]]
def counts : List (Option (Nat × Nat)) := [none, some (100, 0), some (100, 2)]

def verdictCase (k : Kind) (l w : Level) (as : List AState) (c : Option (Nat × Nat)) : Json :=
  let f : Finding := { id := "f", title := "", kind := k, location := .column "t" "c", level := l, without := w
                       source := "", why := ""
                       assumptions := as.zipIdx.map fun (st, i) => { id := s!"a{i}", statement := "", state := st } }
  let cnt := c.map fun (r, x) => ({ finding := "f", rows := r, failing := x } : Count)
  Json.mkObj [("kind", Json.str k.name), ("level", Json.str l.name), ("without", Json.str w.name),
    ("assumptions", Json.arr (as.map (Json.str ·.name)).toArray),
    ("count", match c with | some (r, x) => Json.mkObj [("rows", toJson r), ("failing", toJson x)] | none => .null),
    ("verdict", Json.str (f.verdict cnt).name)]

def verdictCases : List Json :=
  kinds.flatMap fun k => Level.all_levels.flatMap fun l => withouts.flatMap fun w =>
    stateSets.flatMap fun as => counts.map fun c => verdictCase k l w as c

/-! ## A neutral findings file and one database's counts -/

def exampleRow : Json := Json.mkObj [("id", Json.str "r2"), ("a", toJson (10 : Nat))]

def sample : List Finding := [
  { id := "items.total", title := "Some items get no acceptable total", kind := .rows
    location := .column "items" "total", level := .refuted
    source := "Fill.search", why := "An item with b missing gets a null total, which the new required column refuses."
    example_ := some (exampleRow)
    queries := some { count := "SELECT count(*) AS rows, count(*) FILTER (WHERE …) AS failing FROM items"
                      sample := "SELECT id, a, b FROM items WHERE … ORDER BY id LIMIT 10" }
    remedies := [{ id := "default", about := "Fill missing totals with 0.", level := .checked, sql := ["UPDATE items SET total = 0 WHERE total IS NULL"] }] },
  { id := "items.level", title := "Levels are in range for items the app writes", kind := .rows
    location := .column "items" "level", level := .proved, without := .refuted
    source := "a theorem", why := "Proved for rows the app writes; the table alone accepts rows that fail."
    assumptions := [{ id := "only-app", statement := "Only the app writes items.", state := .confirmed }] },
  { id := "migrations/002.sql:4:index-lock", title := "Index built without CONCURRENTLY", kind := .statement
    location := .statement "migrations/002.sql" 4 (some "CREATE INDEX items_a ON items (a)"), level := .refuted
    source := "a linter, rule index-lock", why := "The statement blocks writes while the index builds."
    remedies := [{ id := "safer.lock", about := "CREATE INDEX CONCURRENTLY", level := .assumed, source := some "facets file" }] }]

def db : Counts where
  database := "staging"
  server := "Example SQL 2.1"
  countedAt := "2026-12-01T00:00:00Z"
  counts := [⟨"items.total", 120, 3, [exampleRow]⟩, ⟨"items.level", 120, 0, []⟩]

#guard (Finding.problems sample).isEmpty
#guard (verdicts sample db).map (·.2.name) == ["blocked", "safe", "needs-decision"]

def file : Json := Json.mkObj [
  ("format", Json.str "tribrach.conformance.findings.v1"),
  ("about", Json.str "The verdict rule of tribrach.findings.v1 (Tribrach.Finding.verdictOf). A rows finding whose count has failing rows is blocked. Otherwise the evidence that counts is level, or without when an assumption is rejected. Refuted evidence: a statement finding, or a rows finding with a count, needs a decision; a rows finding with no count is unknown. Tested, checked or proved evidence: safe when no assumption is unconfirmed, else needs-decision. Anything weaker is unknown. Written by tools/FindingCases.lean."),
  ("verdicts", Json.arr verdictCases.toArray),
  ("findings", Finding.file "Neutral findings for the format" none sample),
  ("counts", db.toJson),
  ("expect", Json.mkObj ((verdicts sample db).map fun (id, v) => (id, Json.str v.name)))]

def main (args : List String) : IO UInt32 := do
  let text := file.pretty ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {verdictCases.length} verdict cases"
    return 0
  if (← IO.FS.readFile path) == text then
    IO.println s!"ok   {path}: matches Tribrach.Finding"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/FindingCases.lean write`"
  return 1
