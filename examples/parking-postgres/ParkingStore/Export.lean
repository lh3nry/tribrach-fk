import ParkingStore.Model
import ParkingStore.Tables

/-!
# `lake exe export`: the parking tables and cases

Writes `exported/parking.tables.json` (`tribrach.tables.v1`, the format of
core's `tests/conformance/tables.json`), or with `--check` fails if it is out
of date. A store adapter replays every case against a real database.

* **Model cases** run requests through `persist` and write what it stores.
  Before writing, the tool checks that the reference store
  (`Tribrach.Table.runSteps`) ends with exactly `State.toDb` of the model's
  state, so the rows are the model's.
* **Constraint cases** write rows a faulty writer might: a reused id, a
  missing or reused authorization, a charge or instant out of range, the
  wrong currency or zone, deleting an authorization still in use. Their
  outcomes are the reference store's.

Every inserted row's table checks also agree with the wire type's
`Ty.check`.
-/

open Lean Tribrach Schema Table Parking Payments Meters Store

namespace Export

def now : Int := 1795721400

def env (sid aid : String) (approve : Bool := true) (at_ : Int := now) : Env :=
  ⟨at_, sid, "tok-test-visa", authorize approve aid⟩

structure Case where
  id : String
  about : String
  steps : List Step
  /-- For a model case, the state `persist` ends in. -/
  model : Option State := none

def modelCase (id about : String) (reqs : List (Env × StartRequest)) : Case :=
  { id, about, steps := stepsOf reqs, model := some (runAll reqs).2 }

def modelCases : List Case := [
  modelCase "model.three-zones" "a session in each zone, each with its own authorization"
    [(env "s-1001" "auth-1", ⟨"A1", "AB12CD", 60⟩), (env "s-1002" "auth-2", ⟨"B2", "EV42XYZ9", 240⟩),
     (env "s-1003" "auth-3", ⟨"C3", "ZZ", 15⟩)],
  modelCase "model.declined" "a declined card stores nothing"
    [(env "s-1001" "auth-1" false, ⟨"A1", "AB12CD", 60⟩)],
  modelCase "model.unknown-zone" "a zone with no rate stores nothing"
    [(env "s-1001" "auth-1", ⟨"Z9", "AB12CD", 60⟩)],
  modelCase "model.same-session-id" "a second request given an id already stored is rejected and stores nothing"
    [(env "s-1001" "auth-1", ⟨"A1", "AB12CD", 60⟩), (env "s-1001" "auth-2", ⟨"B2", "CD34EF", 30⟩)],
  modelCase "model.same-authorization" "an authorization id already stored is rejected and stores nothing"
    [(env "s-1001" "auth-1", ⟨"A1", "AB12CD", 60⟩), (env "s-1002" "auth-1", ⟨"A1", "AB12CD", 60⟩)],
  modelCase "model.longest-at-the-last-instant" "the longest session ending at the last second a column holds"
    [(env "s-1001" "auth-1" (at_ := instantMax - 60 * 240), ⟨"A1", "AB12CD", 240⟩)]]

def put (r : Row) (c : String) (v : Value) : Row := r.map (fun p => if p.1 == c then (c, v) else p)

def auth1 : Row := Auth.row ⟨"auth-1", 500, "CAD"⟩
def auth2 : Row := Auth.row ⟨"auth-2", 300, "CAD"⟩
def sess1 : Row := Session.row ⟨"s-1001", "A1", "AB12CD", now, now + 3600, 500, "CAD", "auth-1"⟩

def bad (id about : String) (steps : List Step) : Case := { id, about, steps }

def constraintCases : List Case := [
  bad "constraint.duplicate-session" "a second session with a stored id is refused"
    [.insert "authorizations" auth1, .insert "sessions" sess1, .insert "authorizations" auth2,
     .insert "sessions" (put sess1 "auth" (.text "auth-2"))],
  bad "constraint.reused-authorization" "a second session on one authorization is refused"
    [.insert "authorizations" auth1, .insert "sessions" sess1, .insert "sessions" (put sess1 "id" (.text "s-1002"))],
  bad "constraint.missing-authorization" "a session whose authorization isn't stored is refused"
    [.insert "sessions" sess1],
  bad "constraint.duplicate-authorization" "a second authorization with a stored id is refused"
    [.insert "authorizations" auth1, .insert "authorizations" (put auth2 "id" (.text "auth-1"))],
  bad "constraint.zero-charge" "a session charged nothing is refused"
    [.insert "authorizations" auth1, .insert "sessions" (put sess1 "charged" (.int 0))],
  bad "constraint.over-limit" "an authorization over payments' limit is refused"
    [.insert "authorizations" (put auth1 "amount" (.int (maxAmount + 1)))],
  bad "constraint.currency" "a session in another currency is refused"
    [.insert "authorizations" auth1, .insert "sessions" (put sess1 "currency" (.text "USD"))],
  bad "constraint.zone" "a session in a zone with no rate is refused"
    [.insert "authorizations" auth1, .insert "sessions" (put sess1 "zone" (.text "Z9"))],
  bad "constraint.before-first-instant" "a start before year 0000 is refused"
    [.insert "authorizations" auth1, .insert "sessions" (put sess1 "starts_at" (.int (instantMin - 1)))],
  bad "constraint.after-last-instant" "an expiry after year 9999 is refused"
    [.insert "authorizations" auth1, .insert "sessions" (put sess1 "expires_at" (.int (instantMax + 1)))],
  bad "constraint.at-first-instant" "a start at the first second a column holds is stored"
    [.insert "authorizations" auth1, .insert "sessions" (put sess1 "starts_at" (.int instantMin))],
  bad "constraint.delete-used-authorization" "an authorization a session still uses can't be deleted"
    [.insert "authorizations" auth1, .insert "sessions" sess1, .delete "authorizations" [("id", .text "auth-1")]],
  bad "constraint.delete-session-then-authorization" "once its session is gone, the authorization can be deleted"
    [.insert "authorizations" auth1, .insert "sessions" sess1, .delete "sessions" [("id", .text "s-1001")],
     .delete "authorizations" [("id", .text "auth-1")]]]

def cases : List Case := modelCases ++ constraintCases

def inserted (c : Case) : List (String × Row) :=
  c.steps.filterMap fun | .insert tn r => some (tn, r) | .delete .. => none

def problems : List String :=
  (match build with | .ok _ => [] | .error e => [e]) ++
  (Table.issues tables).map (·.render) ++
  -- model rows are the model's state
  (cases.filterMap fun c => c.model.bind fun st =>
    match runSteps tables c.steps with
    | .inl db => if db.toJson == st.toDb.toJson then none else some s!"{c.id}: the reference store disagrees with the model"
    | .inr (k, r) => some s!"{c.id}: the reference store refused step {k} ({r.reason} {r.detail})") ++
  -- every row's checks agree with its wire type
  (cases.flatMap fun c => (inserted c).filterMap fun (tn, r) =>
    match tableNamed tables tn, [("authorizations", authTy), ("sessions", sessionTy)].find? (·.1 == tn) with
    | some tbl, some (_, ty) =>
      if tbl.checks.all (·.holds r) == ty.check (rowJson tbl r) then none
      else some s!"{c.id}: {tn} row checks disagree with the wire type"
    | _, _ => some s!"{c.id}: no table {tn}") ++
  -- constraint cases other than the two that store rows are refused
  (constraintCases.filterMap fun c =>
    match runSteps tables c.steps, [ "constraint.at-first-instant", "constraint.delete-session-then-authorization"].contains c.id with
    | .inl _, false => some s!"{c.id}: not refused"
    | .inr _, true => some s!"{c.id}: refused"
    | _, _ => none)

def outcomeJson (c : Case) : Json :=
  match runSteps tables c.steps with
  | .inl db => Json.mkObj [("rows", db.toJson)]
  | .inr (k, r) => Json.mkObj [("refused", Json.mkObj [("step", toJson k), ("reason", Json.str r.reason),
      ("detail", Json.str r.detail)])]

def file : Json := Json.mkObj [
  ("format", "tribrach.tables.v1"),
  ("about", "Persisted parking sessions (examples/parking-postgres). Model cases are the rows Parking.Store.persist writes for some requests; constraint cases are rows a faulty writer might send. A store must reach the same rows or refuse the same step for the same reason. Written by `lake exe export`."),
  ("capabilities", Json.arr (Capability.all.map (Json.str ·.name)).toArray),
  ("tables", Json.arr (tables.map Table.toJson).toArray),
  ("cases", Json.arr (cases.map (fun c => Json.mkObj [("id", Json.str c.id), ("about", Json.str c.about),
    ("steps", Json.arr (c.steps.map Step.toJson).toArray), ("outcome", outcomeJson c)])).toArray)]

def path : System.FilePath := "exported/parking.tables.json"

def run (args : List String) : IO UInt32 := do
  if !problems.isEmpty then
    for p in problems do IO.eprintln s!"problem: {p}"
    return 1
  let text := file.pretty ++ "\n"
  if args == ["--check"] then
    let current ← IO.FS.readFile path
    if current == text then
      IO.println s!"{path} is up to date ({cases.length} cases)"
      return 0
    IO.eprintln s!"{path} is out of date; run `lake exe export`"
    return 1
  IO.FS.createDirAll "exported"
  IO.FS.writeFile path text
  IO.println s!"wrote {path}: {cases.length} cases"
  return 0

end Export
