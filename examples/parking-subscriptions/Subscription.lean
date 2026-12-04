import Tribrach.Interleave

/-!
# A monthly parking subscription, billed through a bank

A parking company sells a monthly agreement. Each month the subscriptions
service renews it by asking the customer's bank to charge the card on file.
The customer can cancel, or withdraw consent to be charged, at any time; a
declined card puts the agreement into a grace period instead of granting
the month.

The rules, one renewal at a time:

1. **One renewal, at most one charge.** A retry (after a timeout, say)
   returns the first charge, never a second.
2. **Never charged after cancelling.**
3. **Never charged without consent.**
4. **A failed charge never grants a paid month.**

The rule cards check each rule against seeded bugs. The interleaving search
then runs renewals, cancellations and withdrawals at once:

* **Read then charge** (the bug): a renewal reads the agreement, then asks
  the bank to charge and records it. A retried renewal, a cancellation or a
  withdrawal of consent can land between the read and the charge. The
  search finds a shortest trace for each of rules 1 to 3.
* **Locked agreement** (the fix): a renewal locks the agreement row while it
  checks and charges (`SELECT … FOR UPDATE`), so a retry, a cancellation or
  a withdrawal waits for it, and then sees the charge (or the agreement
  ended before it). The search finds no race.

The bank's side, `billing.charge`, is a contract: one charge per renewal
id. Projects that implement it pin this example.
-/

open Tribrach Cards

namespace Subscription

inductive Op where
  | renew | decline | cancel | withdraw
  deriving DecidableEq, Repr

/-- One agreement, at one monthly renewal. -/
structure State where
  /-- Not cancelled. -/
  active : Bool := true
  /-- The customer agrees to be charged. -/
  consent : Bool := true
  /-- Charges the bank made for this renewal. -/
  charges : Nat := 0
  /-- The next month is granted as paid. -/
  paidMonth : Bool := false
  /-- A declined card put the agreement in its grace period. -/
  grace : Bool := false
  /-- A charge happened after the agreement was cancelled. -/
  afterCancel : Bool := false
  /-- A charge happened without consent. -/
  withoutConsent : Bool := false
  /-- A renewal holds the agreement row's lock. -/
  locked : Bool := false
  deriving BEq, Repr

def eligible (s : State) : Bool := s.active && s.consent && s.charges == 0

def atMostOnce (s : State) : Bool := s.charges ≤ 1
def notAfterCancel (s : State) : Bool := !s.afterCancel
def notWithoutConsent (s : State) : Bool := !s.withoutConsent
def paidMeansCharged (s : State) : Bool := !s.paidMonth || s.charges ≥ 1

/-- A charge the bank makes, with what the agreement was at that moment. -/
def charge (s : State) : State :=
  { s with charges := s.charges + 1, paidMonth := true, grace := false,
           afterCancel := s.afterCancel || !s.active,
           withoutConsent := s.withoutConsent || !s.consent }

/-- One at a time. -/
abbrev model : Model where
  State := State
  Inv := fun s => atMostOnce s && notAfterCancel s && notWithoutConsent s && paidMeansCharged s
  Op := Op
  step
    | .renew, s => if eligible s then charge s else s
    | .decline, s => if eligible s then { s with grace := true } else s
    | .cancel, s => { s with active := false }
    | .withdraw, s => { s with consent := false }

/-! ## Contracts -/

def renewContract : Contract :=
  { id := ⟨"subscriptions.renew"⟩, leanName := "Subscription.rules", revision := 1, stamp := "5ab5000000000001" }
def cancelContract : Contract :=
  { id := ⟨"subscriptions.cancel"⟩, leanName := "Subscription.rules", revision := 1, stamp := "5ab5000000000002" }
def chargeContract : Contract :=
  { id := ⟨"billing.charge"⟩, leanName := "Subscription.lockedAgreement", revision := 1, stamp := "b111000000000001" }

def rules : List (Rule model) := [
  { name := "Renewing", plain := "A renewal of an active agreement with consent charges once and grants the month; any other renewal changes nothing."
    applies := fun _ o => o == .renew
    holds := fun b _ a => if eligible b then a.charges == 1 && a.paidMonth else a.charges == b.charges && a.paidMonth == b.paidMonth
    contract := some renewContract },
  { name := "Declined card", plain := "A declined card starts the grace period and never grants the month."
    applies := fun _ o => o == .decline
    holds := fun b _ a => a.charges == b.charges && a.paidMonth == b.paidMonth && (!eligible b || a.grace) },
  { name := "Cancelling", plain := "Cancelling ends the agreement and charges nothing."
    applies := fun _ o => o == .cancel
    holds := fun b _ a => !a.active && a.charges == b.charges
    contract := some cancelContract },
  { name := "Withdrawing consent", plain := "Withdrawing consent stops future charges and charges nothing."
    applies := fun _ o => o == .withdraw
    holds := fun b _ a => !a.consent && a.charges == b.charges }]

def bugs : List (Bug model) := [
  { name := "a retried renewal charges again", step := fun o s => match o with
      | .renew => if s.active && s.consent then charge s else s
      | o => model.step o s },
  { name := "a declined card grants the month", step := fun o s => match o with
      | .decline => if eligible s then { s with grace := true, paidMonth := true } else s
      | o => model.step o s },
  { name := "a renewal ignores cancellation", step := fun o s => match o with
      | .renew => if s.consent && s.charges == 0 then charge s else s
      | o => model.step o s },
  { name := "a renewal ignores withdrawn consent", step := fun o s => match o with
      | .renew => if s.active && s.charges == 0 then charge s else s
      | o => model.step o s }]

def showSt (s : State) : String :=
  let agreement := if s.active then "active" else "cancelled"
  let consent := if s.consent then "" else ", consent withdrawn"
  let charged := match s.charges with
    | 0 => "not charged" | 1 => "charged once" | k => s!"charged {k} times"
  let month := if s.paidMonth then ", month granted" else ""
  let grace := if s.grace then ", in grace" else ""
  s!"{agreement}{consent}, {charged}{month}{grace}"

def opName : Op → String
  | .renew => "`renew`" | .decline => "`decline`" | .cancel => "`cancel`" | .withdraw => "`withdraw consent`"

def setup : Setup model where
  ops := [.renew, .decline, .cancel, .withdraw]
  start := {}
  depth := 2
  same := fun a b => { a with locked := false } == { b with locked := false }
  showState := showSt
  showOp := opName
  outcomes := [{}, charge {}, { grace := true }, { active := false }, { consent := false },
    { charge {} with charges := 2 }, { paidMonth := true, grace := true }]
  rules := rules
  bugs := bugs
  text := { start := "an active agreement, not yet charged", reach := "from an active agreement" }

/-! ## Running at the same time -/

/-- Where a renewal is: about to read (`none`) or having read whether to
charge (`some eligible`). Other operations are one step. -/
abbrev Phase := Option Bool

def oneStep : Op → State → State
  | .cancel, s => { s with active := false }
  | .withdraw, s => { s with consent := false }
  | .decline, s => if eligible s then { s with grace := true } else s
  | .renew, s => s

def otherStep : Op → String
  | .cancel => "cancels the agreement"
  | .withdraw => "withdraws consent"
  | .decline => "gets a declined card"
  | .renew => ""

/-- Read then charge: nothing holds the agreement between the read and the
charge. -/
def readThenCharge : Steps model where
  name := "Read then charge"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | .renew, some none, s => some (some (some (eligible s)), s)
    | .renew, some (some true), s => some (none, charge s)
    | .renew, some (some false), s => some (none, s)
    | o, some _, s => some (none, oneStep o s)
    | _, none, _ => none
  showStep
    | .renew, some none => "reads the agreement"
    | .renew, some (some true) => "asks the bank to charge, and records the charge"
    | .renew, some (some false) => "finds nothing to charge"
    | o, some _ => otherStep o
    | _, none => "done"
  expectProblem := true
  fix := some "Lock the agreement row while renewing (SELECT … FOR UPDATE, then charge with the renewal id as the bank's idempotency key, then commit), so a retry, a cancellation or a withdrawal of consent waits for the renewal and then sees its charge."

/-- Locked agreement: the renewal holds the row from its read to its
commit; everything else that touches the agreement waits. -/
def lockedAgreement : Steps model where
  name := "Locked agreement"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | .renew, some none, s => some (some (some (eligible s)), { s with locked := true })
    | .renew, some (some true), s => some (none, { charge s with locked := false })
    | .renew, some (some false), s => some (none, { s with locked := false })
    | o, some _, s => some (none, oneStep o s)
    | _, none, _ => none
  waits
    | _, some none, s => s.locked
    | _, _, _ => false
  showStep
    | .renew, some none => "locks and reads the agreement"
    | .renew, some (some true) => "asks the bank to charge, records it and commits"
    | .renew, some (some false) => "finds nothing to charge and commits"
    | o, some _ => otherStep o
    | _, none => "done"
  contract := some chargeContract

def concurrency : Concurrency model where
  invariants := [
    ("one renewal, at most one charge", atMostOnce),
    ("never charged after cancelling", notAfterCancel),
    ("never charged without consent", notWithoutConsent),
    ("a failed charge never grants a paid month", paidMeansCharged)]
  width := 2
  variants := [readThenCharge, lockedAgreement]

end Subscription
