import Tribrach.Wire

/-!
# `billing.charge`: the bank's side, on the wire

The subscriptions service renews an agreement by asking the bank to charge
the card on file. This module is that contract: the bank's answer as a Lean
function, the wire mapping, and what compiling it writes to `exported/`:

* `schemas/billing.charge.v1.{request,response}.json`: one JSON Schema per
  message, for generating DTOs;
* `exchanges/billing.charge.v1.json`: requests and the bank's answers, made
  by running `charge`, for a bank to replay against its handler;
* `verdicts/billing.charge.v1.{request,response}.json`: mutated messages and
  whether each is valid, for checking a host's decoder.

The rules the bank keeps, proved below:

1. **One renewal, at most one charge.** `renewalId` is the idempotency key:
   sending the same request again returns the first answer and charges
   nothing (`retry_returns_first`), and reusing a `renewalId` for a
   different request is refused (`reuse_refused`).
2. **No charge on a cancelled agreement, and**
3. **no charge without consent** (`no_new_charge_without_mandate`).
4. **A declined card is no charge** (`declined_is_no_charge`), so the
   subscriptions service can't read a paid month into it.

Each new request charges at most once (`charges_at_most_one_more`).

The wire mapping lives here, not in the model: money is minor units as a
decimal string, ids are lowercase slugs, and the answer is tagged by
`result`.
-/

namespace Billing

open Lean Tribrach Tribrach.Schema Tribrach.Wire

/-! ## Messages -/

def currencies : List String := ["CAD", "USD"]
/-- The most one monthly charge may be, in minor units. -/
def maxAmount : Nat := 100000

structure ChargeRequest where
  agreementId : String
  /-- One per agreement and month, such as `agr-1001-2026-12`. Retries
  send the same one. -/
  renewalId : String
  amount : Nat
  currency : String
  /-- The customer's standing consent to be charged for this agreement. -/
  mandateId : String
  deriving DecidableEq, Repr

inductive ChargeResponse where
  | charged (chargeId : String) (amount : Nat)
  | declined (reason : String)
  | refused (reason : String)
  deriving DecidableEq, Repr

def ChargeResponse.isCharged : ChargeResponse → Bool
  | .charged .. => true
  | _ => false

/-! ## The bank -/

inductive Mandate where
  | active | withdrawn | cancelled
  deriving DecidableEq, Repr

/-- What the bank knows when a request arrives. -/
structure Bank where
  mandate : Mandate := .active
  /-- Whether the card approves a new charge. -/
  approves : Bool := true
  /-- The id the next charge gets. -/
  nextId : String := "ch-501"
  /-- Earlier requests by `renewalId`, with the answers they got. -/
  done : List (ChargeRequest × ChargeResponse) := []

def Bank.charges (b : Bank) : Nat := (b.done.filter (·.2.isCharged)).length

def Bank.earlier (b : Bank) (id : String) : Option (ChargeRequest × ChargeResponse) :=
  b.done.find? (·.1.renewalId == id)

/-- The answer to a request that isn't a retry. -/
def fresh (b : Bank) (q : ChargeRequest) : ChargeResponse :=
  match b.mandate with
  | .withdrawn => .refused "no consent"
  | .cancelled => .refused "agreement cancelled"
  | .active => if b.approves then .charged b.nextId q.amount else .declined "card declined"

/-- The bank's answer, and what it knows after. -/
def charge (b : Bank) (q : ChargeRequest) : Bank × ChargeResponse :=
  match b.earlier q.renewalId with
  | some (q0, r0) => (b, if q0 == q then r0 else .refused "renewal id already used")
  | none => let r := fresh b q; ({ b with done := b.done ++ [(q, r)] }, r)

/-! ## The rules -/

theorem earlier_append_self (b : Bank) (q : ChargeRequest) (r : ChargeResponse)
    (h : b.earlier q.renewalId = none) :
    Bank.earlier { b with done := b.done ++ [(q, r)] } q.renewalId = some (q, r) := by
  simp only [Bank.earlier] at *
  rw [List.find?_append, h]
  simp

/-- Rule 1: the same request again gets the same answer and changes nothing. -/
theorem retry_returns_first (b : Bank) (q : ChargeRequest) :
    charge (charge b q).1 q = ((charge b q).1, (charge b q).2) := by
  unfold charge
  cases h : b.earlier q.renewalId with
  | some e =>
    obtain ⟨q0, r0⟩ := e
    simp [h]
  | none => simp [earlier_append_self b q _ h]

/-- Rule 1: a `renewalId` already used for another request is refused, and
nothing changes. -/
theorem reuse_refused (b : Bank) (q q0 : ChargeRequest) (r0 : ChargeResponse)
    (h : b.earlier q.renewalId = some (q0, r0)) (hne : q0 ≠ q) :
    charge b q = (b, .refused "renewal id already used") := by
  simp [charge, h, hne]

theorem charges_append (b : Bank) (q : ChargeRequest) (r : ChargeResponse) :
    Bank.charges { b with done := b.done ++ [(q, r)] } = b.charges + (if r.isCharged then 1 else 0) := by
  simp only [Bank.charges, List.filter_append, List.length_append]
  cases h : r.isCharged <;> simp [List.filter, h]

/-- Each request charges at most once. -/
theorem charges_at_most_one_more (b : Bank) (q : ChargeRequest) :
    (charge b q).1.charges ≤ b.charges + 1 := by
  unfold charge
  cases b.earlier q.renewalId with
  | some e => simp
  | none =>
    simp only [charges_append]
    split <;> omega

/-- Rules 2 and 3: unless the mandate is active, nothing new is charged. -/
theorem no_new_charge_without_mandate (b : Bank) (q : ChargeRequest) (h : b.mandate ≠ .active) :
    (charge b q).1.charges = b.charges := by
  unfold charge
  cases b.earlier q.renewalId with
  | some e => simp
  | none =>
    simp only [charges_append, fresh]
    cases hm : b.mandate <;> simp_all [ChargeResponse.isCharged]

/-- Rule 4: a declined card is no charge. -/
theorem declined_is_no_charge (b : Bank) (q : ChargeRequest) (h : b.approves = false) :
    (charge b q).1.charges = b.charges := by
  unfold charge
  cases b.earlier q.renewalId with
  | some e => simp
  | none =>
    simp only [charges_append, fresh]
    cases b.mandate <;> simp [h, ChargeResponse.isCharged]

/-! ## Wire codecs -/

def money : Codec Nat :=
  (Codec.decimal (min := some 1) (max := some (maxAmount : Int))).map Int.toNat (fun n => (n : Int))
    |>.doc "Minor units (cents), as a decimal string."

def slugId : Codec String := Codec.str (minLen := some 1) (maxLen := some 64) (pat := some .slug)
def reason : Codec String := Codec.str (minLen := some 1)

def ChargeRequest.codec : Codec ChargeRequest :=
  Obj.build ChargeRequest.mk
    |>.field "agreementId" slugId (·.agreementId)
    |>.field "renewalId" (slugId.doc "Idempotency key: one per agreement and month; retries send the same one.") (·.renewalId)
    |>.field "amount" money (·.amount)
    |>.field "currency" (Codec.enum (currencies.map fun c => (c, c))) (·.currency)
    |>.field "mandateId" slugId (·.mandateId)
    |>.codec

def ChargeResponse.codec : Codec ChargeResponse :=
  Codec.tagged "result" [
    Obj.case "charged"
      (Obj.build (fun (i : String) (a : Nat) => (i, a))
        |>.field "chargeId" slugId (·.1)
        |>.field "amount" money (·.2))
      (fun | .charged i a => some (i, a) | _ => none)
      (fun (i, a) => .charged i a),
    Obj.case "declined" (Obj.build id |>.field "reason" reason id)
      (fun | .declined w => some w | _ => none) .declined,
    Obj.case "refused" (Obj.build id |>.field "reason" reason id)
      (fun | .refused w => some w | _ => none) .refused]

/-! ## Samples and their mutations -/

def junk : List Json :=
  [Json.null, true, 0, 1, Json.num ⟨25, 1⟩, "", "0", "1", "100001", "-5", "1_000", "Agr-1",
   "agr 1", "-agr", "EUR", "charged", "refused", Json.arr #[], Json.mkObj []]

def keys (j : Json) : List String :=
  match j with
  | .obj kvs => kvs.foldl (fun acc k _ => acc ++ [k]) []
  | _ => []

def without (j : Json) (k : String) : Json :=
  Json.mkObj ((keys j).filter (· != k) |>.filterMap fun k' => (j.getObjVal? k').toOption.map (k', ·))

/-- The message, with an extra field, with each field dropped, and with each
field replaced by junk. -/
def variants (j : Json) : List Json :=
  let ks := keys j
  j :: j.setObjVal! "extra" 1 :: ks.map (without j) ++ ks.flatMap fun k => junk.map fun v => j.setObjVal! k v

def req (renewal : String) (amt : Nat) (cur : String := "CAD") : ChargeRequest :=
  ⟨"agr-1001", renewal, amt, cur, "mdt-77"⟩

def requests : List ChargeRequest :=
  [1, 4500, maxAmount].flatMap fun a => currencies.map fun c => req "agr-1001-2026-12" a c

def responses : List ChargeResponse :=
  [.charged "ch-501" 4500, .charged "ch-501" maxAmount, .declined "card declined",
   .refused "no consent", .refused "agreement cancelled", .refused "renewal id already used"]

#guard ChargeRequest.codec.roundtrips requests
#guard ChargeResponse.codec.roundtrips responses
#guard ChargeRequest.codec.agrees (requests.flatMap fun q => variants (ChargeRequest.codec.enc q))
#guard ChargeResponse.codec.agrees (responses.flatMap fun r => variants (ChargeResponse.codec.enc r))

def verdicts (c : Codec α) (samples : List α) : List (Json × Bool) :=
  samples.flatMap fun a => (variants (c.enc a)).map fun j => (j, c.ty.check j)

/-! ## Exchanges, made by running the bank -/

def mandateName : Mandate → String
  | .active => "active" | .withdrawn => "withdrawn" | .cancelled => "cancelled"

/-- What the bank knows, as the exchange's `given`. -/
def given (b : Bank) : Json :=
  Json.mkObj [("mandate", Json.str (mandateName b.mandate)),
    ("card", Json.str (if b.approves then "approve" else "decline")),
    ("nextChargeId", Json.str b.nextId),
    ("earlier", Json.arr (b.done.map fun (q, r) => Json.mkObj [
      ("request", ChargeRequest.codec.enc q), ("response", ChargeResponse.codec.enc r)]).toArray)]

def ok (id : String) (b : Bank) (q : ChargeRequest) : Exchange :=
  { id, given := given b, request := ChargeRequest.codec.enc q,
    response := some (ChargeResponse.codec.enc (charge b q).2) }

def bad (id : String) (request : Json) : Exchange :=
  { id, given := given {}, request, status := 400 }

/-- The bank after the December renewal was charged. -/
def afterFirst : Bank := (charge {} (req "agr-1001-2026-12" 4500)).1

/-- Each valid case's bank and request. -/
def oks : List (String × Bank × ChargeRequest) := [
  ("first-charge", {}, req "agr-1001-2026-12" 4500),
  ("at-the-limit", {}, req "agr-1001-2026-12" maxAmount "USD"),
  ("retry-returns-first-charge", { afterFirst with nextId := "ch-502" }, req "agr-1001-2026-12" 4500),
  ("renewal-id-reused", { afterFirst with nextId := "ch-502" }, req "agr-1001-2026-12" 9000),
  ("next-month", { afterFirst with nextId := "ch-502" }, req "agr-1001-2027-01" 4500),
  ("card-declined", { approves := false }, req "agr-1001-2026-12" 4500),
  ("retry-after-decline", (charge { approves := false } (req "agr-1001-2026-12" 4500)).1,
    req "agr-1001-2026-12" 4500),
  ("consent-withdrawn", { mandate := .withdrawn }, req "agr-1001-2026-12" 4500),
  ("agreement-cancelled", { mandate := .cancelled }, req "agr-1001-2026-12" 4500),
  ("retry-after-cancel", { afterFirst with mandate := .cancelled, nextId := "ch-502" },
    req "agr-1001-2026-12" 4500)]

def cases : List Exchange := oks.map (fun (id, b, q) => ok id b q) ++ [
  bad "zero" (Json.mkObj [("agreementId", "agr-1001"), ("renewalId", "agr-1001-2026-12"),
    ("amount", "0"), ("currency", "CAD"), ("mandateId", "mdt-77")]),
  bad "over-the-limit" (Json.mkObj [("agreementId", "agr-1001"), ("renewalId", "agr-1001-2026-12"),
    ("amount", "100001"), ("currency", "CAD"), ("mandateId", "mdt-77")]),
  bad "amount-as-number" (Json.mkObj [("agreementId", "agr-1001"), ("renewalId", "agr-1001-2026-12"),
    ("amount", 4500), ("currency", "CAD"), ("mandateId", "mdt-77")]),
  bad "no-renewal-id" (Json.mkObj [("agreementId", "agr-1001"), ("amount", "4500"),
    ("currency", "CAD"), ("mandateId", "mdt-77")]),
  bad "uppercase-renewal-id" (Json.mkObj [("agreementId", "agr-1001"), ("renewalId", "AGR-1001-2026-12"),
    ("amount", "4500"), ("currency", "CAD"), ("mandateId", "mdt-77")]),
  bad "unknown-currency" (Json.mkObj [("agreementId", "agr-1001"), ("renewalId", "agr-1001-2026-12"),
    ("amount", "4500"), ("currency", "EUR"), ("mandateId", "mdt-77")])]

-- Status 200 exactly when the request decodes.
#guard cases.all fun x => (ChargeRequest.codec.dec x.request).isSome == (x.status == 200)
-- The retry gets the first charge's id, not the next one.
#guard (cases.find? (·.id == "retry-returns-first-charge")).bind (·.response) ==
  some (ChargeResponse.codec.enc (.charged "ch-501" 4500))

/-! ## The expected failure

A bank that skips the `renewalId` lookup charges the retry again: replayed
against the exported exchanges, it fails `retry-returns-first-charge` (and
`renewal-id-reused` and `retry-after-cancel`). This is
what the exchanges are for. -/

def naiveCharge (b : Bank) (q : ChargeRequest) : ChargeResponse := fresh b q

/-- The exchange ids a bank answering with `f` gets wrong. -/
def bankStates : List (Option (Bank × ChargeRequest)) :=
  cases.map fun x => (oks.find? (·.1 == x.id)).map (·.2)

def failing (f : Bank → ChargeRequest → ChargeResponse) : List String :=
  (cases.zip bankStates).filterMap fun (x, b?) => b?.bind fun (b, q) =>
    if some (ChargeResponse.codec.enc (f b q)) == x.response then none else some x.id

#guard failing (fun b q => (charge b q).2) == []
#guard failing naiveCharge ==
  ["retry-returns-first-charge", "renewal-id-reused", "retry-after-cancel"]

/-! ## Files -/

def schemaBase : String := "https://example.com/parking-subscriptions/schemas/"

def schemaOf (name title : String) (c : Codec α) : Schema :=
  { id := schemaBase ++ name ++ ".json", title, root := c.ty,
    description := some "Generated from examples/parking-subscriptions/Billing.lean." }

def verdictsFile (name : String) (vs : List (Json × Bool)) : Export.File :=
  { path := s!"exported/verdicts/{name}.json",
    text := renderJson (Json.mkObj [("format", "tribrach.verdicts.v1"),
      ("schema", Json.str (schemaBase ++ name ++ ".json")),
      ("cases", Json.arr (vs.map fun (j, ok) =>
        Json.mkObj [("doc", j), ("accept", Json.bool ok)]).toArray)])
      ["format", "schema", "cases", "doc", "accept"] ++ "\n" }

def files : Export.Files := ⟨[
  (schemaOf "billing.charge.v1.request" "billing.charge v1 request" ChargeRequest.codec).file
    "exported/schemas/billing.charge.v1.request.json",
  (schemaOf "billing.charge.v1.response" "billing.charge v1 response" ChargeResponse.codec).file
    "exported/schemas/billing.charge.v1.response.json",
  verdictsFile "billing.charge.v1.request" (verdicts ChargeRequest.codec (requests.take 2)),
  verdictsFile "billing.charge.v1.response" (verdicts ChargeResponse.codec responses),
  exchangesFile "billing.charge" 1 cases "exported/exchanges/billing.charge.v1.json"]⟩

#tribrach_write Billing.files

end Billing
