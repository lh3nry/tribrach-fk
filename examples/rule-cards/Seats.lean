import Tribrach.Cards

/-!
# Rule cards for a two-seat booking

Everything here is the project's own: the model, its rules, three seeded bugs
and one question. Each rule names the requirements in `SPEC.md` it states,
with the stamp of the text it was written from. The search, the cards, the findings and the page come from
`Tribrach.Cards`.
-/

open Tribrach Tribrach.Cards Tribrach.Spec

namespace Seats

inductive Op where
  | book
  | cancel

/-- Two seats. Booking when full and cancelling when empty change nothing. -/
abbrev model : Model where
  State := Nat
  Inv := fun n => n ≤ 2
  Op := Op
  step
    | .book, n => if n < 2 then n + 1 else n
    | .cancel, n => n - 1

def rules : List (Rule model) := [
  { name := "Booking", plain := "Booking takes one more seat while one is free."
    applies := fun n o => o matches .book && n < 2, holds := fun n _ a => a == n + 1
    requirements := [req "FR-001" "60b10264a6bd8d40", req "US1-AS1" "94375348c9b8bd86"] },
  { name := "Booking when full", plain := "Booking when both seats are taken changes nothing."
    applies := fun n o => o matches .book && n == 2, holds := fun n _ a => a == n
    requirements := [req "FR-002" "06232a50d644f548", req "US1-AS2" "5cc3a96fab05e870"] },
  { name := "Cancelling", plain := "Cancelling frees one seat, if any is taken."
    applies := fun _ o => o matches .cancel, holds := fun n _ a => a == n - 1
    requirements := [req "FR-003" "2f60d84b63623a5d", req "US2-AS1" "d08e788a8ed8d647"] }]

def bugs : List (Bug model) := [
  { name := "booking when full overbooks", step := fun o n => match o with
      | .book => n + 1 | .cancel => n - 1 },
  { name := "booking takes two seats", step := fun o n => match o with
      | .book => min 2 (n + 2) | .cancel => n - 1 },
  { name := "cancelling frees every seat", step := fun o n => match o with
      | .book => model.step .book n | .cancel => 0 }]

def setup : Setup model where
  ops := [.book, .cancel]
  start := 0
  same := (· == ·)
  showState := fun n => s!"{n} of 2 taken"
  showOp := fun | .book => "`book`" | .cancel => "`cancel`"
  outcomes := [0, 1, 2, 3]
  rules := rules
  bugs := bugs
  questions := [{ ask := "Can more than two seats be taken?", Memo := Unit, init := ()
                  same := fun _ _ => true, track := fun _ _ _ _ => (), goal := fun _ n => n > 2 }]
  text := { start := "no seats taken", reach := "from no seats taken" }
  notRules := [("SC-001", "a speed target, measured in the running service")]

end Seats
