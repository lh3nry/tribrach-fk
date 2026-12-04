import Tribrach.Interleave

/-!
# A retried payment that charges twice

A client sends "charge this order" with an idempotency key. The network
drops the reply, so the client sends the same request again with the same
key. The promise: **one key is charged at most once.** A retry gets the
earlier charge back instead of a new one.

One at a time, the model keeps it. The question is what two copies of the
same request do when they arrive at the same time.

* **Check then insert:** the server looks the key up, and if no charge has
  it, charges the card and inserts the charge row. Both copies look the
  key up before either has inserted, both find nothing, and the card is
  charged twice. Each request succeeded on its own terms.
* **Unique key:** the charge row's key has a unique index, and the server
  claims the key first (`INSERT … ON CONFLICT DO NOTHING`). The second
  copy's insert waits for the first one's commit, then finds the key taken
  and returns the earlier charge. The search finds no race.
-/

open Tribrach Cards

namespace Charge

inductive Op where
  | charge
  deriving DecidableEq, Repr

/-- The charges table, for one idempotency key. -/
structure State where
  /-- Committed charge rows with the key: each one is money taken. -/
  charges : Nat := 0
  /-- Whether a transaction holds an uncommitted row for the key, which
  the unique index makes other inserts of the key wait for. -/
  claimed : Bool := false
  deriving BEq, Repr

/-- One key is charged at most once. -/
def atMostOnce (s : State) : Bool := s.charges ≤ 1

/-- One at a time: the first request charges, a retry returns that charge. -/
abbrev model : Model where
  State := State
  Inv := fun s => atMostOnce s = true
  Op := Op
  step
    | .charge, s => if s.charges == 0 then { s with charges := 1 } else s

def rules : List (Rule model) := [
  { name := "Charging", plain := "A request charges the card once; a retry with the same key gets that charge back."
    applies := fun _ _ => true
    holds := fun b _ a => a.charges == max b.charges 1 }]

def bugs : List (Bug model) := [
  { name := "a retry charges again", step := fun o s => match o with
      | .charge => { s with charges := s.charges + 1 } },
  { name := "a request returns without charging", step := fun o s => match o with
      | .charge => s }]

def showSt (s : State) : String :=
  match s.charges with
  | 0 => "no charge for the key"
  | 1 => "one charge for the key"
  | k => s!"{k} charges for the key"

def setup : Setup model where
  ops := [.charge]
  start := {}
  depth := 2
  same := (· == ·)
  showState := showSt
  showOp := fun | .charge => "`charge`"
  outcomes := [{}, { charges := 1 }, { charges := 2 }]
  rules := rules
  bugs := bugs
  text := { start := "no charge for the key", reach := "from no charge" }

/-! ## Running at the same time -/

/-- Where a request is: about to look up or claim the key (`none`), or
holding the answer (`some true`: the key already has a charge). -/
abbrev Phase := Option Bool

/-- Check then insert: the lookup and the insert are separate statements,
and nothing stops a second lookup in between. -/
def checkThenInsert : Steps model where
  name := "Check then insert"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | .charge, some none, s => some (some (some (s.charges > 0)), s)
    | .charge, some (some true), s => some (none, s)
    | .charge, some (some false), s => some (none, { s with charges := s.charges + 1 })
    | _, none, _ => none
  showStep
    | _, some none => "looks the key up"
    | _, some (some true) => "finds a charge and returns it"
    | _, some (some false) => "finds none, charges the card and inserts the charge"
    | _, none => "done"
  expectProblem := true
  fix := some "Give the charge's key a unique index and claim the key first (INSERT … ON CONFLICT DO NOTHING), so a second copy of the request waits for the first one's commit and then returns its charge."

/-- Unique key: claiming the key is the insert, so a second claim waits
for the first one's commit. -/
def uniqueKey : Steps model where
  name := "Unique key"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | .charge, some none, s =>
      if s.charges > 0 then some (some (some true), s)
      else some (some (some false), { s with claimed := true })
    | .charge, some (some true), s => some (none, s)
    | .charge, some (some false), s => some (none, { s with charges := s.charges + 1, claimed := false })
    | _, none, _ => none
  waits
    | _, some none, s => s.claimed
    | _, _, _ => false
  showStep
    | _, some none => "claims the key"
    | _, some (some true) => "finds the key taken and returns the earlier charge"
    | _, some (some false) => "charges the card and commits"
    | _, none => "done"

def concurrency : Concurrency model where
  invariants := [("one key is charged at most once", atMostOnce)]
  width := 2
  variants := [checkThenInsert, uniqueKey]

end Charge

namespace Charge

/-! Checks not shown on the page. -/

-- Run one at a time, check then insert is fine: the race needs two copies
-- of the request in flight.
#guard (setup.raceReport { concurrency with width := 1 } checkThenInsert).races.isEmpty

end Charge
