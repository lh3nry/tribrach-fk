import Charge
import Tribrach.TriageRaces

/-!
# Triage for the retried payment

`lake exe triage reports.json` replays each report one at a time, then,
for one the replay can't explain or calls a code bug, takes a second look
with the interleaving search (`Tribrach.TriageRaces`). A customer charged
twice by one retry replays as "breaks a rule"; the second look says it
reproduces when the two copies run at once, with the shortest trace and the
fix.
-/

open Lean Tribrach

namespace Charge

def broken (s : State) : List String :=
  if atMostOnce s then [] else ["one key is charged at most once"]

theorem broken_sound (s : State) (h : broken s = []) : model.Inv s := by
  unfold broken at h
  show atMostOnce s = true
  cases hs : atMostOnce s <;> simp_all

def subject : Triage.Subject model where
  version := "payment-retry.v1"
  initial := {}
  equal := fun a b => a.charges == b.charges
  broken := broken
  sound := broken_sound
  decodeState := fun j => do
    let charges ← j.getObjValAs? Nat "charges"
    return { charges }
  encodeState := fun s => Json.mkObj [("charges", toJson s.charges)]
  decodeOp := fun j =>
    match j.getObjValAs? String "op" with
    | .ok "charge" => .ok .charge
    | .ok other => .unknown other
    | .error e => .malformed e

end Charge

def main (args : List String) : IO UInt32 :=
  Triage.main Charge.subject args (TriageRaces.second Charge.subject Charge.setup Charge.concurrency)
