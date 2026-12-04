import Billing
import Tribrach.Kernel
import Tribrach.Interleave

/-!
# `billing.charge`: the decision as a kernel

`Billing.charge` does two things: it looks the `renewalId` up among earlier
requests, and it decides the answer. In a real bank the lookup is the
shell's job (a query, under a lock, in a transaction); the decision is
pure. This module splits them:

* `decide` is the decision alone, given what the lookup found, and
  `charge_is_lookup_then_decide` proves `charge` is exactly "look up, then
  decide";
* `body` is `decide` written as a `Tribrach.Kernel` expression, and
  `body_is_decide` proves it means the same thing for every input;
* compiling writes `exported/kernels/billing.charge.decide.json`
  (`tribrach.kernel.v1`): the types, the expression and cases computed
  from `decide`, for an instrument to print as host code and replay.

So a bank that runs the printed kernel inside its own lookup gives the
answers the rules in `Billing` are proved about. The lookup and the lock
around it stay the bank's code.
-/

namespace Billing.Kernel

open Billing Tribrach.Kernel
open Tribrach.Cards (Steps Concurrency Setup)

/-- The answer, given what the lookup of `q.renewalId` found. -/
def decide (b : Bank) (earlier : Option (ChargeRequest × ChargeResponse))
    (q : ChargeRequest) : ChargeResponse :=
  match earlier with
  | some (q0, r0) => if q0 == q then r0 else .refused "renewal id already used"
  | none => fresh b q

theorem charge_is_lookup_then_decide (b : Bank) (q : ChargeRequest) :
    (charge b q).2 = decide b (b.earlier q.renewalId) q := by
  unfold charge decide
  cases b.earlier q.renewalId with
  | none => rfl
  | some p => rfl

/-! ## The kernel -/

def requestFields : List String := ["agreementId", "renewalId", "amount", "currency", "mandateId"]

def refused (reason : String) : Expr := .mk "ChargeResponse" "refused" [("reason", .str reason)]

/-- `decide`, as a kernel expression over `bank`, `earlier` and `request`. -/
def body : Expr :=
  .ite (.is (.var "earlier") "some")
    (.ite (fieldsEq requestFields (.get (.val (.var "earlier")) "request") (.var "request"))
      (.get (.val (.var "earlier")) "response")
      (refused "renewal id already used"))
    (.ite (.is (.get (.var "bank") "mandate") "withdrawn") (refused "no consent")
      (.ite (.is (.get (.var "bank") "mandate") "cancelled") (refused "agreement cancelled")
        (.ite (.get (.var "bank") "approves")
          (.mk "ChargeResponse" "charged"
            [("chargeId", .get (.var "bank") "nextId"), ("amount", .get (.var "request") "amount")])
          (.mk "ChargeResponse" "declined" [("reason", .str "card declined")]))))

/-! ## Values -/

def encRequest (q : ChargeRequest) : Val :=
  .obj "" [("agreementId", .str q.agreementId), ("renewalId", .str q.renewalId),
    ("amount", .int q.amount), ("currency", .str q.currency), ("mandateId", .str q.mandateId)]

def encResponse : ChargeResponse → Val
  | .charged id a => .obj "charged" [("chargeId", .str id), ("amount", .int a)]
  | .declined r => .obj "declined" [("reason", .str r)]
  | .refused r => .obj "refused" [("reason", .str r)]

def encMandate : Mandate → Val
  | .active => .obj "active" []
  | .withdrawn => .obj "withdrawn" []
  | .cancelled => .obj "cancelled" []

/-- The part of `Bank` the decision reads; `done` is the shell's lookup. -/
def encBank (b : Bank) : Val :=
  .obj "" [("mandate", encMandate b.mandate), ("approves", .bool b.approves), ("nextId", .str b.nextId)]

def encEarlier : Option (ChargeRequest × ChargeResponse) → Val
  | none => .none
  | some (q0, r0) => .some (.obj "" [("request", encRequest q0), ("response", encResponse r0)])

def inputs (b : Bank) (e : Option (ChargeRequest × ChargeResponse)) (q : ChargeRequest) :
    List (String × Val) :=
  [("bank", encBank b), ("earlier", encEarlier e), ("request", encRequest q)]

/-! ## The proof -/

/-- Comparing the five fields, as the kernel does, is comparing requests. -/
theorem fields_match_iff (a b : ChargeRequest) :
    (a.agreementId = b.agreementId ∧ a.renewalId = b.renewalId ∧ (a.amount : Int) = (b.amount : Int) ∧
      a.currency = b.currency ∧ a.mandateId = b.mandateId) ↔ a = b := by
  cases a; cases b
  constructor
  · rintro ⟨rfl, rfl, h, rfl, rfl⟩
    have : _ := Int.ofNat_inj.mp h
    subst this; rfl
  · intro h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem body_is_decide (b : Bank) (e : Option (ChargeRequest × ChargeResponse)) (q : ChargeRequest) :
    eval (envOf (inputs b e q)) body = encResponse (decide b e q) := by
  rcases b with ⟨m, ap, nid, done⟩
  cases e with
  | none =>
    cases m <;> cases ap <;> rfl
  | some p =>
    rcases p with ⟨q0, r0⟩
    simp only [eval, evalFields, envOf, inputs, encEarlier, encBank, encRequest, body, fieldsEq,
      requestFields, decide, Val.tag, Val.unwrap, Val.field, Val.scalarEq, Val.isTrue, refused]
    simp [List.lookup]
    simp only [fields_match_iff]
    by_cases h : q0 = q <;> simp [h, encResponse]


/-! ## Cases

Every mandate and card answer, against no earlier request, an earlier
identical request with each kind of answer, and an earlier request that
differs in one field. -/

def baseRequest : ChargeRequest := req "agr-1001-2026-12" 4500

def changedRequests : List ChargeRequest :=
  [{ baseRequest with agreementId := "agr-1002" }, { baseRequest with renewalId := "agr-1001-2027-01" },
   { baseRequest with amount := 9000 }, { baseRequest with currency := "USD" },
   { baseRequest with mandateId := "mdt-78" }]

def earliers : List (Option (ChargeRequest × ChargeResponse)) :=
  none :: responses.map (fun r => some (baseRequest, r)) ++
    changedRequests.map fun q0 => some (q0, .charged "ch-501" q0.amount)

def banks : List Bank :=
  [Mandate.active, .withdrawn, .cancelled].flatMap fun m =>
    [true, false].map fun ap => { mandate := m, approves := ap, nextId := "ch-502" }

def kernelCases : List Case :=
  banks.flatMap fun b => earliers.map fun e =>
    { inputs := inputs b e baseRequest, output := encResponse (decide b e baseRequest) }

/-! ## The shell, under concurrency

A bank runs `decide` between its own steps: look the renewal id up, decide,
record the answer. Two copies of a request (a retry sent before the first
answered) can interleave those steps. The search runs both shells on the
real `decide`, against what one-at-a-time `charge` allows:

* **Look up, then decide**: both copies read "no earlier request", both
  decide, and the card is charged twice;
* **Locked renewal id**: each copy locks the renewal id before the lookup
  and unlocks after recording, so the second sees the first's answer. No
  race. This is the order the export asks the host's shell to follow.
-/

/-- The bank, and whether a request holds the renewal id's lock. -/
structure ShellState where
  bank : Bank := {}
  locked : Bool := false

def ShellState.same (a b : ShellState) : Bool :=
  a.bank.done == b.bank.done && a.locked == b.locked

/-- One at a time: `charge`. -/
abbrev shellModel : Tribrach.Model where
  State := ShellState
  Inv := fun s => s.bank.charges ≤ 1
  Op := ChargeRequest
  step q s := ({ s with bank := (charge s.bank q).1 } : ShellState)

def shellSetup : Tribrach.Cards.Setup shellModel where
  ops := [baseRequest, { baseRequest with amount := 9000 }]
  start := {}
  depth := 1
  same := ShellState.same
  showState s := s!"{s.bank.charges} charges, {s.bank.done.length} answers recorded"
  showOp q := s!"charge {q.amount} for {q.renewalId}"
  outcomes := []
  rules := []

/-- Where a request is in its shell. -/
inductive Phase where
  | start
  | locked
  | read (earlier : Option (ChargeRequest × ChargeResponse))
  | recorded
  | unlocked
  deriving DecidableEq

def record (b : Bank) (e : Option (ChargeRequest × ChargeResponse)) (q : ChargeRequest) : Bank :=
  match e with
  | none => { b with done := b.done ++ [(q, decide b none q)] }
  | some _ => b

def lookupThenDecide : Steps shellModel where
  name := "Look up, then decide"
  Local := Phase
  sameLocal := (· == ·)
  begin _ := .start
  next
    | q, .start, s => some (.read (s.bank.earlier q.renewalId), s)
    | q, .read e, s => some (.recorded, { s with bank := record s.bank e q })
    | _, _, _ => none
  showStep
    | _, .start => "reads earlier requests for the renewal id"
    | _, .read none => "finds none, decides and records the answer"
    | _, .read (some _) => "finds one and returns its answer"
    | _, _ => "done"
  expectProblem := true
  fix := some "Lock the renewal id before the lookup and unlock after recording the answer."

def lockedRenewal : Steps shellModel where
  name := "Locked renewal id"
  Local := Phase
  sameLocal := (· == ·)
  begin _ := .start
  next
    | _, .start, s => some (.locked, { s with locked := true })
    | q, .locked, s => some (.read (s.bank.earlier q.renewalId), s)
    | q, .read e, s => some (.recorded, { s with bank := record s.bank e q })
    | _, .recorded, s => if s.locked then some (.unlocked, { s with locked := false }) else none
    | _, .unlocked, _ => none
  waits
    | _, .start, s => s.locked
    | _, _, _ => false
  showStep
    | _, .start => "locks the renewal id"
    | _, .locked => "reads earlier requests for the renewal id"
    | _, .read none => "finds none, decides and records the answer"
    | _, .read (some _) => "finds one, decides from it"
    | _, .recorded => "unlocks"
    | _, .unlocked => "done"

def shellConcurrency : Concurrency shellModel where
  invariants := [("a renewal id is charged at most once", fun s => s.bank.charges ≤ 1)]
  width := 2
  variants := [lookupThenDecide, lockedRenewal]

#guard !(shellSetup.raceReport shellConcurrency lookupThenDecide).races.isEmpty
#guard (shellSetup.raceReport shellConcurrency lockedRenewal).races.isEmpty
#guard shellSetup.raceProblems shellConcurrency == []

def shell : Shell :=
  { checkedBy := "Billing.Kernel.lockedRenewal",
    steps := [
      ⟨"lock", "the renewal id (request.renewalId)"⟩,
      ⟨"read", "the earlier request with that renewal id and its answer (earlier)"⟩,
      ⟨"decide", "the kernel, on the bank, earlier and the request"⟩,
      ⟨"write", "the request and its answer, when there was no earlier request"⟩,
      ⟨"unlock", "the renewal id"⟩] }

/-! ## The export -/

def decls : List Decl := [
  .enum "Mandate" ["active", "withdrawn", "cancelled"],
  .record "ChargeRequest" [⟨"agreementId", .str⟩, ⟨"renewalId", .str⟩, ⟨"amount", .int⟩,
    ⟨"currency", .str⟩, ⟨"mandateId", .str⟩],
  .union "ChargeResponse" [("charged", [⟨"chargeId", .str⟩, ⟨"amount", .int⟩]),
    ("declined", [⟨"reason", .str⟩]), ("refused", [⟨"reason", .str⟩])],
  .record "Bank" [⟨"mandate", .named "Mandate"⟩, ⟨"approves", .bool⟩, ⟨"nextId", .str⟩],
  .record "Earlier" [⟨"request", .named "ChargeRequest"⟩, ⟨"response", .named "ChargeResponse"⟩]]

def kernel : Kernel :=
  { id := "billing.charge.decide", lean := "Billing.Kernel.decide", theorem_ := "Billing.Kernel.body_is_decide",
    decls, params := [⟨"bank", .named "Bank"⟩, ⟨"earlier", .opt (.named "Earlier")⟩,
      ⟨"request", .named "ChargeRequest"⟩],
    result := .named "ChargeResponse", body, cases := kernelCases, shell := some shell }

#guard kernelCases.length == 72
#guard kernel.typeErrors == []
#guard kernel.disagreements == []

/-! ## The expected failures

Kernels the proof would reject, caught by the cases too: one that skips the
lookup charges every retry again, and one that compares only the amount
answers a reused renewal id with the earlier charge. -/

def skipsLookup : Expr :=
  .ite (.is (.get (.var "bank") "mandate") "withdrawn") (refused "no consent")
    (.ite (.is (.get (.var "bank") "mandate") "cancelled") (refused "agreement cancelled")
      (.ite (.get (.var "bank") "approves")
        (.mk "ChargeResponse" "charged"
          [("chargeId", .get (.var "bank") "nextId"), ("amount", .get (.var "request") "amount")])
        (.mk "ChargeResponse" "declined" [("reason", .str "card declined")])))

def comparesAmountOnly : Expr :=
  .ite (.is (.var "earlier") "some")
    (.ite (fieldsEq ["amount"] (.get (.val (.var "earlier")) "request") (.var "request"))
      (.get (.val (.var "earlier")) "response")
      (refused "renewal id already used"))
    skipsLookup

-- 61 of 72: it agrees only where the earlier answer happens to be the fresh one.
#guard ({ kernel with body := skipsLookup }).disagreements.length == 61
-- The four changed requests that keep the amount, against each bank.
#guard ({ kernel with body := comparesAmountOnly }).disagreements.length == 24

def kernelFiles : Tribrach.Export.Files :=
  ⟨[{ path := "exported/kernels/billing.charge.decide.json", text := kernel.render }]⟩

#tribrach_write Billing.Kernel.kernelFiles

end Billing.Kernel
