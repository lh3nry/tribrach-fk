import ParkingStore.Minutes
import Tribrach.Finding

/-!
# Findings for the parking backfills

What a DBA reads before running the version 2 and 3 backfills of
`sessions`, as `tribrach.findings.v1` (`exported/parking.findings.json`).
Each finding is static: the queries that count affected rows on a real
database, and the SQL of each remedy, depend on the store, so a data pack
supplies them (`findings` takes them as functions); this file exports the
findings without them.

* `sessions.minutes`: **proved** for every row the app writes
  (`minutes_conform_model`), under the assumption that only the app writes
  `sessions`. Without it the evidence is **refuted**: the table accepts a
  session that ends as it starts. So the verdict is `needs-decision` until
  someone confirms the assumption (then `safe`) or rejects it (then a count
  decides). Remedies: clamp (`clamped_conforms`, proved), or repair the
  rows the sample lists.
* `sessions.grace_until`: **refuted** with no assumption to lean on: the
  model doesn't bound expiries, and an expiry in the last five minutes of
  9999 has no acceptable value. A count decides. Remedy: cap the value at
  the end of the instant range, which a bounded search finds no
  counterexample for (**checked**).
-/

namespace Parking.Store.Findings

open Lean Tribrach Table Finding Parking.Store.Minutes

/-- The grace fill capped at the last instant the column accepts. -/
def graceCapped : Fill := { col := "grace_until", expr := .min (.lit instantMax) grace.expr }

-- No row the search tries has no acceptable capped value.
#guard (graceCapped.search v1 v3 sample).1.isNone
#guard graceCapped.expr.eval nearEnd == .int instantMax

def setOf (id : String) : FillSet := ((fillSets.find? (·.id == id)).getD
  { id, about := "", old := v1, new := v1, fill, cases := [] })

def onlyApp : Assumption :=
  { id := "only-app-writes"
    statement := "Only the parking app writes sessions: no imports, manual edits or other services, so every stored row is one the model can write." }

/-- The findings, given a store's count queries and remedy SQL for a fill. -/
def findings (queries : FillSet → Option Queries) (sql : FillSet → Fill → List String) : List Finding := [
  { id := "sessions.minutes", title := "Some sessions the table accepts get no acceptable minutes"
    kind := .rows, location := .column "sessions" "minutes"
    level := .proved, without := .refuted
    source := "Parking.Store.Minutes.minutes_conform_model; without the assumption, Fill.search (Parking.Store.Minutes.searched)"
    why := "Every session the app writes gets 15 to 240 minutes (proved). The table only checks each instant on its own, so it also accepts a session that ends as it starts, which would get 0 minutes, below the new range of 1 to 240."
    example_ := some (rowToJson zeroLength)
    queries := queries (setOf "minutes")
    remedies := [
      { id := "clamp", about := "Fill with min(240, max(1, (expires_at - starts_at) / 60)) instead: every row the table accepts gets a value in range, and a zero-length session reads as one minute."
        level := .proved, source := some "Parking.Store.Minutes.clamped_conforms", sql := sql (setOf "minutes") clamped },
      { id := "repair-rows", about := "Fix or remove the rows the sample query lists, then run the fill as planned."
        level := .assumed }]
    assumptions := [onlyApp] },
  { id := "sessions.grace_until", title := "Sessions that expire in the last five minutes of 9999 get no acceptable grace time"
    kind := .rows, location := .column "sessions" "grace_until"
    level := .refuted
    source := "Fill.search (Parking.Store.Minutes.graceSearched)"
    why := "The model doesn't bound expiries, and the table accepts any instant up to the end of 9999. An expiry in its last five minutes would get a grace_until past the end of the range."
    example_ := some (rowToJson nearEnd)
    queries := queries (setOf "grace-until")
    remedies := [
      { id := "cap", about := "Fill with min(end of 9999, expires_at + 300): the grace time stops at the last instant the column accepts."
        level := .checked, source := some "Parking.Store.Findings.graceCapped (Fill.search finds no row)"
        sql := sql (setOf "grace-until") graceCapped }] }]

def static : List Finding := findings (fun _ => none) (fun _ _ => [])

#guard (Finding.problems static).isEmpty
-- With no count and the assumption unconfirmed: needs a decision; with no
-- assumption to lean on, the grace finding is unknown until counted.
#guard static.map (fun f => (f.verdict none).name) == ["needs-decision", "unknown"]
#guard (static.map fun f => (f.verdict (some { finding := f.id, rows := 1000, failing := 0 })).name) ==
  ["needs-decision", "needs-decision"]
#guard (static.map fun f => (f.verdict (some { finding := f.id, rows := 1000, failing := 3 })).name) ==
  ["blocked", "blocked"]
-- Confirming the assumption makes the minutes finding safe; rejecting it
-- leaves the search's counterexample, so a count decides.
def withState (st : AState) : List String :=
  static.take 1 |>.map fun f => ({ f with assumptions := [{ onlyApp with state := st }] }.verdict none).name
#guard withState .confirmed == ["safe"]
#guard withState .rejected == ["unknown"]

def findingsPath : System.FilePath := "exported/parking.findings.json"

def findingsText : String := (Finding.file
  "Findings for the parking sessions backfills, without store queries or remedy SQL (a data pack adds them for its store). Written by `lake exe export`."
  (some "examples/parking-postgres/ParkingStore/Findings.lean") static).pretty ++ "\n"

end Parking.Store.Findings
