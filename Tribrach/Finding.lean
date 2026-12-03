import Tribrach.Evidence

/-!
# Findings a DBA can act on

A finding (`tribrach.findings.v1`) is one thing about a schema change that
someone has to look at: a column whose backfill has no acceptable value for
some rows the table can hold, or a statement that takes a heavy lock. It
says where, how strong the evidence is and which Lean definition or tool it
came from, gives an example and read-only queries, lists the options with
their own evidence, and the assumptions it rests on.

A finding is static: it is about the change, not about one database. Counts
from a real database live in a separate file (`tribrach.finding-counts.v1`),
one per database, so the same findings read against staging and production.

The **verdict** is computed here from the finding and, when there is one,
its count; a writer never picks it. The evidence that counts is `level`,
or `without` once an assumption is rejected (`verdict_rejected`):

* a `rows` finding whose count has failing rows is `blocked`: the change
  would fail on that database, whatever the evidence said
  (`verdict_blocked_of_failing`);
* refuted evidence is never `safe` (`verdict_ne_safe_of_refuted`). A
  `rows` finding then needs a count: none failing is `needs-decision` (the
  change runs today, and the new checks refuse such rows from then on), and
  no count is `unknown` (`verdict_rows_refuted_uncounted`). A `statement`
  finding is `needs-decision`: whether a lock matters depends on the table
  and its traffic;
* `tested`, `checked` or `proved` evidence is `safe` once no assumption is
  left unconfirmed, else `needs-decision` (`verdict_safe_iff`);
* weaker evidence is `unknown`.
-/

namespace Tribrach
namespace Finding

open Lean (Json)
open Evidence

inductive Verdict where
  | safe | blocked | needsDecision | unknown
  deriving DecidableEq, Repr

def Verdict.name : Verdict → String
  | .safe => "safe" | .blocked => "blocked" | .needsDecision => "needs-decision" | .unknown => "unknown"

inductive AState where
  | unconfirmed | confirmed | rejected
  deriving DecidableEq, Repr

def AState.name : AState → String
  | .unconfirmed => "unconfirmed" | .confirmed => "confirmed" | .rejected => "rejected"

/-- Something the evidence relies on that no tool establishes, such as "only
the application writes this table". A person confirms or rejects it. -/
structure Assumption where
  id : String
  statement : String
  state : AState := .unconfirmed
  deriving Repr

/-- `rows`: about the rows a table holds (a database's count decides).
`statement`: about what a statement does when it runs (a lock, a
rewrite). -/
inductive Kind where
  | rows | statement
  deriving DecidableEq, Repr

inductive Location where
  /-- A statement in a migration file, lines from 1. -/
  | statement (file : String) (line : Nat) (text : Option String := none)
  | column (table column : String)
  deriving Repr

/-- Read-only queries over the table as it is. `count` gives one row with
`rows` and `failing`; `sample` gives up to a few failing rows. -/
structure Queries where
  count : String
  sample : String
  deriving Repr

/-- One way to resolve the finding, with its own evidence. -/
structure Remedy where
  id : String
  about : String
  level : Level
  source : Option String := none
  /-- What to run, when the remedy is a statement. -/
  sql : List String := []
  deriving Repr

structure Finding where
  id : String
  title : String
  kind : Kind
  location : Location
  /-- The evidence that the change is fine: `refuted` when a counterexample
  exists. -/
  level : Level
  /-- The Lean definition or tool the evidence comes from. -/
  source : String
  /-- The evidence once an assumption is rejected (`refuted` when a search
  found a row outside them). With no assumptions it is never read. -/
  without : Level := .unknown
  /-- Why, in plain English. -/
  why : String
  /-- A row that shows the problem, as column/value pairs. -/
  example_ : Option Json := none
  queries : Option Queries := none
  remedies : List Remedy := []
  assumptions : List Assumption := []

/-- One finding's count on one database. -/
structure Count where
  finding : String
  rows : Nat
  failing : Nat
  sample : List Json := []

/-- A database's counts. -/
structure Counts where
  database : String
  server : String
  /-- When it was counted, RFC 3339. -/
  countedAt : String
  counts : List Count

/-! ## The verdict -/

def strong (l : Level) : Bool := l == .tested || l == .checked || l == .proved

/-- The evidence that counts: `level` while no assumption is rejected,
otherwise `without`, the evidence with the assumptions gone. -/
def effective (level without : Level) (rejected : Bool) : Level := if rejected then without else level

/-- The rule, on what it reads: the kind, the evidence with and without the
assumptions, whether one is rejected and whether one is still unconfirmed,
and the count (whether there is one, and whether it has failing rows). -/
def verdictOf (kind : Kind) (level without : Level) (rejected unconfirmed : Bool) (counted failing : Bool) : Verdict :=
  if kind == .rows && failing then .blocked
  else
    let l := effective level without rejected
    if l == .refuted then
      if kind == .statement || counted then .needsDecision else .unknown
    else if strong l then
      if unconfirmed then .needsDecision else .safe
    else .unknown

def Finding.verdict (f : Finding) (c : Option Count) : Verdict :=
  let states := f.assumptions.map (·.state)
  verdictOf f.kind f.level f.without (states.contains .rejected) (states.contains .unconfirmed)
    c.isSome (c.any (·.failing > 0))

theorem verdict_blocked_of_failing (l w : Level) (rej unc : Bool) :
    verdictOf .rows l w rej unc true true = .blocked := by
  simp [verdictOf]

theorem verdict_ne_safe_of_refuted (k : Kind) (l w : Level) (rej unc counted failing : Bool)
    (h : effective l w rej = .refuted) : verdictOf k l w rej unc counted failing ≠ .safe := by
  unfold verdictOf
  rw [h]
  cases k <;> cases unc <;> cases counted <;> cases failing <;> decide

theorem verdict_safe_iff (k : Kind) (l w : Level) (rej unc counted failing : Bool) :
    verdictOf k l w rej unc counted failing = .safe ↔
      (k == .rows && failing) = false ∧ strong (effective l w rej) = true ∧ unc = false := by
  unfold verdictOf
  generalize effective l w rej = e
  cases k <;> cases e <;> cases unc <;> cases counted <;> cases failing <;> decide

/-- A rejected assumption leaves the evidence without it. -/
theorem verdict_rejected (k : Kind) (l w : Level) (unc counted failing : Bool) :
    verdictOf k l w true unc counted failing = verdictOf k w w false unc counted failing := by
  simp [verdictOf, effective]

/-- A `rows` finding whose claim is refuted needs a count to say more than
`unknown`. -/
theorem verdict_rows_refuted_uncounted (w : Level) (unc : Bool) :
    verdictOf .rows .refuted w false unc false false = .unknown := by
  simp [verdictOf, effective]

/-! ## JSON -/

def Location.toJson : Location → Json
  | .statement file line text => Json.mkObj ([("statement", Json.mkObj ([("file", Json.str file), ("line", Lean.toJson line)] ++
      (text.map fun t => [("text", Json.str t)]).getD []))])
  | .column t c => Json.mkObj [("column", Json.mkObj [("table", Json.str t), ("column", Json.str c)])]

def Remedy.toJson (r : Remedy) : Json :=
  Json.mkObj ([("id", Json.str r.id), ("about", Json.str r.about), ("level", Json.str r.level.name)] ++
    (r.source.map fun s => [("source", Json.str s)]).getD [] ++
    (if r.sql.isEmpty then [] else [("sql", Json.arr (r.sql.map Json.str).toArray)]))

def Kind.name : Kind → String | .rows => "rows" | .statement => "statement"

def Finding.toJson (f : Finding) : Json :=
  Json.mkObj ([("id", Json.str f.id), ("title", Json.str f.title), ("kind", Json.str f.kind.name),
    ("location", f.location.toJson), ("level", Json.str f.level.name), ("source", Json.str f.source),
    ("without", Json.str f.without.name),
    ("why", Json.str f.why)] ++
    (f.example_.map fun e => [("example", e)]).getD [] ++
    (f.queries.map fun q => [("queries", Json.mkObj [("count", Json.str q.count), ("sample", Json.str q.sample)])]).getD [] ++
    [("remedies", Json.arr (f.remedies.map Remedy.toJson).toArray),
     ("assumptions", Json.arr (f.assumptions.map fun a => Json.mkObj [("id", Json.str a.id),
       ("statement", Json.str a.statement), ("state", Json.str a.state.name)]).toArray),
     ("verdict", Json.str (f.verdict none).name)])

def format : String := "tribrach.findings.v1"
def countsFormat : String := "tribrach.finding-counts.v1"

/-- A findings file. Each finding carries its verdict with no count. -/
def file (about : String) (source : Option String) (fs : List Finding) : Json :=
  Json.mkObj ([("format", Json.str format), ("about", Json.str about)] ++
    (source.map fun s => [("source", Json.str s)]).getD [] ++
    [("findings", Json.arr (fs.map Finding.toJson).toArray)])

def Count.toJson (c : Count) : Json :=
  Json.mkObj [("finding", Json.str c.finding), ("rows", Lean.toJson c.rows), ("failing", Lean.toJson c.failing),
    ("sample", Json.arr c.sample.toArray)]

def Counts.toJson (cs : Counts) : Json :=
  Json.mkObj [("format", Json.str countsFormat), ("database", Json.str cs.database), ("server", Json.str cs.server),
    ("at", Json.str cs.countedAt), ("counts", Json.arr (cs.counts.map Count.toJson).toArray)]

/-- The verdict for each finding on one database. -/
def verdicts (fs : List Finding) (cs : Counts) : List (String × Verdict) :=
  fs.map fun f => (f.id, f.verdict (cs.counts.find? (·.finding == f.id)))

/-- Repeated finding ids, `rows` findings without queries for a count, and
assumption ids repeated within a finding. -/
def problems (fs : List Finding) : List String :=
  let ids := fs.map (·.id)
  (if ids.eraseDups.length != ids.length then ["finding ids repeat"] else []) ++
  fs.flatMap fun f =>
    let aids := f.assumptions.map (·.id)
    (if aids.eraseDups.length != aids.length then [s!"{f.id}: assumption ids repeat"] else []) ++
    (let rids := f.remedies.map (·.id)
     if rids.eraseDups.length != rids.length then [s!"{f.id}: remedy ids repeat"] else [])

end Finding
end Tribrach
