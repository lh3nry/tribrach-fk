import Tribrach.Conflicts

/-!
# Parking refunds: two rules that can't both hold

A parking payment can be refunded, and payments are settled with the card
network in batches. Two teams each wrote a reasonable rule:

* **Refund window** (support): a refund asked for within 30 minutes of
  paying is granted.
* **No refunds after settlement** (finance): once a payment is settled, it
  is never refunded.

A batch can settle a payment inside its refund window. Then a refund
request falls under both rules, and no outcome satisfies both: granting it
breaks finance's rule, refusing it breaks support's. The conflict check
finds this from the rules alone, before any code is written.

The fixed rule set keeps both promises by saying which wins: after
settlement, a refund inside the window is paid back as a credit, a new
entry, rather than by reversing the payment.
-/

open Tribrach Cards

namespace Refunds

inductive Op where
  | pay | settle | closeWindow | refund
  deriving DecidableEq, Repr

structure State where
  paid : Bool := false
  /-- Still within 30 minutes of paying. -/
  inWindow : Bool := false
  settled : Bool := false
  /-- The payment itself was reversed. -/
  reversed : Bool := false
  /-- A credit was issued instead. -/
  credited : Bool := false
  deriving BEq, Repr

/-- A payment is returned at most once, one way or the other. -/
def returnedOnce (s : State) : Bool := !(s.reversed && s.credited)

/-- What the operations do, before anyone decides refunds: a refund here
reverses the payment whenever it is inside the window. -/
abbrev model : Model where
  State := State
  Inv := fun s => returnedOnce s = true
  Op := Op
  step
    | .pay, s => if s.paid then s else { s with paid := true, inWindow := true }
    | .settle, s => if s.paid then { s with settled := true } else s
    | .closeWindow, s => { s with inWindow := false }
    | .refund, s =>
      if s.paid && s.inWindow && !s.reversed && !s.credited then { s with reversed := true } else s

def returned (s : State) : Bool := s.reversed || s.credited

def refundAsked (b : State) (o : Op) : Bool := o == .refund && b.paid && !returned b

/-- Support's rule. -/
def refundWindow : Rule model :=
  { name := "Refund window", plain := "A refund asked for within 30 minutes of paying is granted."
    applies := fun b o => refundAsked b o && b.inWindow
    holds := fun _ _ a => returned a }

/-- Finance's rule, as first written. -/
def noRefundAfterSettlement : Rule model :=
  { name := "No refunds after settlement", plain := "Once a payment is settled, it is never refunded."
    applies := fun b o => refundAsked b o && b.settled
    holds := fun _ _ a => !returned a }

/-- Finance's rule, fixed: a settled payment is never reversed; a refund
of it is a credit. -/
def noReversalAfterSettlement : Rule model :=
  { name := "No reversal after settlement", plain := "Once a payment is settled, it is never reversed; a refund of it is issued as a credit."
    applies := fun b o => refundAsked b o && b.settled
    holds := fun _ _ a => !a.reversed }

/-- Refunds outside the window are refused, before or after settlement. -/
def windowCloses : Rule model :=
  { name := "Window closes", plain := "A refund asked for after the window has closed is refused."
    applies := fun b o => refundAsked b o && !b.inWindow
    holds := fun _ _ a => !returned a }

def showSt (s : State) : String :=
  if !s.paid then "nothing paid" else
  let parts := [if s.inWindow then "inside the refund window" else "after the refund window",
    if s.settled then "settled" else "not settled yet"] ++
    (if s.reversed then ["reversed"] else []) ++ (if s.credited then ["credited"] else [])
  "paid, " ++ ", ".intercalate parts

def outcomes : List State :=
  [{}, { paid := true, inWindow := true, settled := true, credited := true },
   { paid := true, inWindow := true, settled := true, reversed := true },
   { paid := true, inWindow := true, settled := true }]

def base (rules : List (Rule model)) : Setup model where
  ops := [.pay, .settle, .closeWindow, .refund]
  start := {}
  depth := 3
  same := (· == ·)
  showState := showSt
  showOp := fun
    | .pay => "`pay`" | .settle => "`settle`" | .closeWindow => "`close window`" | .refund => "`refund`"
  outcomes := outcomes
  rules := rules
  text := { start := "nothing paid", reach := "from nothing paid" }

/-- The rules as the two teams wrote them: they conflict. -/
def asWritten : Setup model := base [refundWindow, noRefundAfterSettlement, windowCloses]

/-- The rules once finance's says how a settled payment is refunded. -/
def fixed : Setup model := base [refundWindow, noReversalAfterSettlement, windowCloses]

-- The written rules clash exactly once: the window against settlement.
#guard asWritten.conflicts.map (fun c => (c.first.name, c.second.name)) ==
  [("Refund window", "No refunds after settlement")]
#guard fixed.conflicts.isEmpty

end Refunds
