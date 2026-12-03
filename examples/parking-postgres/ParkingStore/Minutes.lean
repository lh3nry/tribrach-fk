import ParkingStore.Tables
import Tribrach.Conform

/-!
# Can every stored session get a length in minutes?

A later version adds `sessions.minutes`, required and between 1 and 240,
filled by a backfill from the two instants every row has:
`minutes = (expires_at - starts_at) / 60`.

`ParkingStore.Backfill` proves the backfill *process* writes `f old` into
every row under concurrent writes. This file asks the question before it:
does an acceptable value exist for every row?

* `minutes_conform_model`: yes, for every session the model can store. A
  priced session's expiry is its start plus a valid length (15 to 240
  minutes), so the filled value passes the new checks.
* not for every row the `sessions` table can hold. The table checks each
  instant on its own; nothing in it ties the expiry to the start (see
  `ParkingStore.Tables`). `Fill.search` finds a row it accepts with
  `expires_at = starts_at`, which gets `minutes = 0`; `zeroLength_minutes`
  proves the new check refuses that value. Whether the table accepts the
  row is `checked` (`#guard`), since pattern checks don't reduce in the
  kernel.

* `clamped_conforms`: clamping the value into range,
  `min(240, max(1, …))`, conforms for every row the table accepts. That's
  one of the options a DBA picks between, not a default.
* A second fill, `grace_until = expires_at + 300`, where the search finds an
  expiry near the end of 9999 with no acceptable value.

* `clamped_breaks_charge`: a clamped row passes the column and breaks the
  charge rule, which spans columns.
* `fillSets`: every case as `tribrach.fill-cases.v1`, written to
  `exported/parking.fills.json` by `lake exe export`.

So the proof covers rows written through the model, and a real database's
rows outside it are an empirical question: a count of rows where the filled
value fails the new checks. That count is what a DBA decides on (repair,
default, quarantine), and it needs a store, so it isn't run here.
-/

namespace Parking.Store.Minutes

open Lean Tribrach Schema Table

def minutesTy : Ty := .int (some 1) (some 240)

def sessionTy2 : Ty := match sessionTy with
  | .obj fs => .obj (fs ++ [req "minutes" minutesTy])
  | t => t

def empty : Table := { name := "sessions", columns := [], primaryKey := [], checks := [] }

def sessionsOf (ty : Ty) : Table := match Table.ofTy "sessions" ty ["id"] (unique := [["auth"]])
    (foreignKeys := [{ cols := ["auth"], table := "authorizations", refCols := ["id"], onDelete := .restrict }]) with
  | .ok t => t
  | .error _ => empty

/-- `sessions` today, and with the `minutes` column. -/
def v1 : Table := sessionsOf sessionTy
def v2 : Table := sessionsOf sessionTy2

/-- The new column's checks. -/
def minutesChecks : List Check := [.notNull "minutes", .range "minutes" (some 1) (some 240)]

/-- The backfill's value. -/
def fill : Fill := { col := "minutes", expr := .div (.sub (.col "expires_at") (.col "starts_at")) 60 }

theorem v2_checks : v2.checks = v1.checks ++ minutesChecks := by rfl

theorem v1_cols : v1.checks.all (·.col != "minutes") = true := by decide +kernel

/-- Rows the model writes: a priced session's row. -/
def FromModel (r : Row) : Prop := ∃ s : Session, s.priced ∧ r = s.row

theorem eval_row (s : Session) : fill.expr.eval s.row = .int ((s.expiresAt - s.startsAt).tdiv 60) := by
  simp [fill, Expr.eval, Expr.eval.bin, Session.row, Row.get]

/-- **Every session the model can store gets an acceptable value.** -/
theorem minutes_conform_model : ConformsOn FromModel v1 v2 fill := by
  apply conformsOn_of_column FromModel v1 v2 fill minutesChecks v2_checks
  · intro c hc
    have := List.all_eq_true.mp v1_cols c hc
    simpa [fill] using this
  · intro c hc; simp [minutesChecks] at hc; rcases hc with rfl | rfl <;> rfl
  · rintro r ⟨s, ⟨rate, m, _, hm, hexp, _⟩, rfl⟩ _ c hc
    rw [eval_row, hexp]
    have hd : (s.startsAt + 60 * (m : Int) - s.startsAt).tdiv 60 = m := by
      rw [show s.startsAt + 60 * (m : Int) - s.startsAt = 60 * (m : Int) by omega]
      exact Int.mul_tdiv_cancel_left _ (by decide)
    rw [hd]
    have ⟨h15, h240, _⟩ := hm
    simp [minutesChecks] at hc
    rcases hc with rfl | rfl
    · rfl
    · simp [Check.holdsOn]; omega

/-- A row the `sessions` table accepts, to vary in the search. -/
def sample : Row :=
  [("id", .text "s1"), ("zone", .text "A1"), ("plate", .text "AB12"), ("starts_at", .int 1767225600),
   ("expires_at", .int 1767226500), ("charged", .int 125), ("currency", .text "CAD"), ("auth", .text "a1")]

/-- The sample with a session that ends as it starts: the `sessions` table
accepts it (checked by `#guard`: pattern checks don't reduce in the kernel,
so this is `checked`, not `proved`), and its filled `minutes` is 0. -/
def zeroLength : Row := setAll sample [("starts_at", .int 1767225600), ("expires_at", .int 1767225600)]

#guard v1.valid sample
#guard v1.valid zeroLength
#guard !v2.valid (fill.apply zeroLength)

/-- **The new check refuses the value**: `minutes` would be 0. -/
theorem zeroLength_minutes : fill.expr.eval zeroLength = .int 0 ∧
    (Check.range "minutes" (some 1) (some 240)).holdsOn (fill.expr.eval zeroLength) = false := by
  have h : fill.expr.eval zeroLength = .int 0 := by
    simp [fill, zeroLength, sample, setAll, Expr.eval, Expr.eval.bin, Row.get]
  exact ⟨h, by rw [h]; rfl⟩

/-- The bounded search's first counterexample, the new checks it fails,
and the rows tried. -/
def searched : Option (Row × List Check) × Nat := fill.search v1 v2 sample

#guard searched.1.isSome

/-! ## Cases the search doesn't reach

A session that ends before it starts truncates toward zero, as SQL does;
a row with no expiry is refused by the old table already, and would get no
value. -/

def negative : Row := setAll sample [("starts_at", .int 1767225600), ("expires_at", .int 1767225510)]
def noExpiry : Row := sample.filter (·.1 != "expires_at")

#guard fill.expr.eval negative == .int (-1)
#guard v1.valid negative && !v2.valid (fill.apply negative)
#guard fill.expr.eval noExpiry == .null
#guard !v1.valid noExpiry
#guard (v2.failing (fill.apply noExpiry)).map (Check.id "sessions") == ["sessions.expires_at.notNull", "sessions.minutes.notNull"]

/-! ## The clamping option

One answer a DBA can give for rows outside the model: clamp the value
into range, `min(240, max(1, (expires_at - starts_at) / 60))`. That fill
conforms for **every** row the table accepts, model or not. It changes
what a stored row means (a zero-length session reads as one minute), so it
is a decision, not a default. -/

def clamped : Fill := { col := "minutes", expr := .min (.lit 240) (.max (.lit 1) fill.expr) }

/-- The table's instant checks, at their place in its check list. -/
theorem v1_instants : (v1.checks.drop 8).take 4 =
    [.notNull "starts_at", .range "starts_at" (some instantMin) (some instantMax),
     .notNull "expires_at", .range "expires_at" (some instantMin) (some instantMax)] := by rfl

theorem mem_v1 {c : Check} (h : c ∈ (v1.checks.drop 8).take 4) : c ∈ v1.checks :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem holds_of_valid {r : Row} (hv : valid v1 r = true) {c : Check} (h : c ∈ (v1.checks.drop 8).take 4) :
    c.holdsOn (r.get c.col) = true :=
  List.all_eq_true.mp hv c (mem_v1 h)

theorem int_of_holds {v : Value} {c : String} {lo hi : Option Int}
    (h1 : (Check.notNull c).holdsOn v = true) (h2 : (Check.range c lo hi).holdsOn v = true) : ∃ a, v = .int a := by
  cases v with
  | null => simp only [Check.holdsOn] at h1; exact absurd h1 (by decide)
  | int i => exact ⟨i, rfl⟩
  | _ => simp [Check.holdsOn] at h2

/-- **Clamping conforms for every row the table accepts.** -/
theorem clamped_conforms : Conforms v1 v2 clamped := by
  apply conformsOn_of_column _ v1 v2 clamped minutesChecks v2_checks
  · intro c hc
    have := List.all_eq_true.mp v1_cols c hc
    simpa [clamped] using this
  · intro c hc; simp [minutesChecks] at hc; rcases hc with rfl | rfl <;> rfl
  · intro r _ hv c hc
    have hs : ∀ c ∈ [Check.notNull "starts_at", .range "starts_at" (some instantMin) (some instantMax),
        .notNull "expires_at", .range "expires_at" (some instantMin) (some instantMax)],
        c.holdsOn (r.get c.col) = true := fun c h => holds_of_valid hv (by rw [v1_instants]; exact h)
    obtain ⟨a, ha⟩ := int_of_holds (hs (.notNull "starts_at") (by simp)) (hs (.range "starts_at" (some instantMin) (some instantMax)) (by simp))
    obtain ⟨b, hb⟩ := int_of_holds (hs (.notNull "expires_at") (by simp)) (hs (.range "expires_at" (some instantMin) (some instantMax)) (by simp))
    simp only [Check.col] at ha hb
    have he : clamped.expr.eval r = .int (min 240 (max 1 ((b - a).tdiv 60))) := by
      simp [clamped, fill, Expr.eval, Expr.eval.bin, ha, hb]
    rw [he]
    simp [minutesChecks] at hc
    rcases hc with rfl | rfl
    · rfl
    · simp [Check.holdsOn]; omega

#guard clamped.expr.eval zeroLength == .int 1
#guard (clamped.search v1 v2 sample).1.isNone

/-! ## A second fill: a grace period

`sessions` gains a required instant `grace_until`, five minutes after
expiry: `expires_at + 300`. The search finds that an expiry in the last
five minutes of 9999 has no acceptable value; the model doesn't bound
expiries that far out either, so this one isn't covered by a model proof. -/

def sessionTy3 : Ty := match sessionTy with
  | .obj fs => .obj (fs ++ [req "grace_until" (.str (pat := some .instant))])
  | t => t

def v3 : Table := sessionsOf sessionTy3

def grace : Fill := { col := "grace_until", expr := .add (.col "expires_at") (.lit 300) }

def graceSearched : Option (Row × List Check) × Nat := grace.search v1 v3 sample

#guard v1.valid sample && v3.valid (grace.apply sample)
#guard match graceSearched.1 with
  | some (r, fs) => r.get "expires_at" == .int (instantMax - 1) && fs.map (Check.id "sessions") == ["sessions.grace_until.range"]
  | none => false

/-! ## Clamping passes the column and breaks the charge

A session's charge is the zone's rate for its length (`Meters.charge`), a
rule across columns that no column check sees. A clamped row keeps its
charge while its minutes change, so the two disagree: `clamped_conforms`
is about the column, not about the session making sense. -/

/-- The charge rule on a filled row: the zone's rate for its minutes. -/
def chargeAgrees (r : Row) : Bool :=
  match r.get "zone", r.get "minutes", r.get "charged" with
  | .text z, .int m, .int c => match Meters.rate? z with
    | some rate => m ≥ 0 && (Meters.charge rate m.toNat : Int) == c
    | none => false
  | _, _, _ => false

/-- **A clamped row passes the new column and breaks the charge rule**:
the sample (zone A1, 15 minutes, 125 charged) keeps the rule once filled;
the zero-length row is clamped to 1 minute, whose charge would be 0, not
125. -/
theorem clamped_breaks_charge :
    chargeAgrees (fill.apply sample) = true ∧ chargeAgrees (clamped.apply zeroLength) = false := by
  constructor <;> simp [chargeAgrees, Fill.apply, clamped, fill, sample, zeroLength, setAll, Expr.eval,
    Expr.eval.bin, Row.get, Meters.rate?, Meters.zones, Meters.charge] <;> decide

/-! ## Named cases (`exported/parking.fills.json`)

The rows above, and a few more, as `tribrach.fill-cases.v1`, so a change to
the model, the tables or a fill shows up as a changed file, and a store can
run the same rows. -/

def span (starts ends : Int) : Row := setAll sample [("starts_at", .int starts), ("expires_at", .int ends)]

def t0 : Int := 1767225600

def overMax : Row := span t0 (t0 + 241 * 60)
def notWhole : Row := span t0 (t0 + 899)
def nearEnd : Row := span t0 (instantMax - 1)

/-- The rows each minutes fill is tried on. -/
def minuteRows : List (String × String × Row) := [
  ("model-15-minutes", "a session the model writes: 15 minutes", sample),
  ("zero-length", "ends as it starts: 0 minutes", zeroLength),
  ("negative", "ends 90 s before it starts: truncates to -1", negative),
  ("over-240", "241 minutes (a manual extension)", overMax),
  ("not-whole-minutes", "899 s truncates to 14: the column accepts it, though the model only writes 15-minute steps", notWhole),
  ("no-expiry", "no expiry: the old table refuses it and the value is null", noExpiry),
  ("ends-near-9999", "an expiry at the end of the instant range: far over 240 minutes", nearEnd)] ++
  (match searched.1 with
   | some (r, _) => [("search-found", "the bounded search's first row", r)]
   | none => [])

/-- Cases from rows and each row's declared expectation. A row with none
declared gets one no fill can meet, so the build fails until it's added. -/
def withExpect (rows : List (String × String × Row)) (es : List (String × Expect)) : List FillCase :=
  rows.map fun (id, about, row) =>
    { id, about, row, expect := ((es.find? (·.1 == id)).map (·.2)).getD (.refuses ["no expectation declared"]) }

def range : Expect := .refuses ["sessions.minutes.range"]

def fillSets : List FillSet := [
  { id := "minutes", about := "sessions.minutes = (expires_at - starts_at) / 60, required, 1 to 240"
    old := v1, new := v2, fill
    cases := withExpect minuteRows [
      ("model-15-minutes", .accepts), ("zero-length", range), ("negative", range), ("over-240", range),
      ("not-whole-minutes", .accepts),
      ("no-expiry", .refuses ["sessions.expires_at.notNull", "sessions.minutes.notNull"]),
      ("ends-near-9999", range), ("search-found", range)] },
  { id := "minutes-clamped", about := "sessions.minutes = min(240, max(1, (expires_at - starts_at) / 60))"
    old := v1, new := v2, fill := clamped
    cases := withExpect minuteRows [
      ("model-15-minutes", .accepts), ("zero-length", .accepts), ("negative", .accepts), ("over-240", .accepts),
      ("not-whole-minutes", .accepts),
      ("no-expiry", .refuses ["sessions.expires_at.notNull", "sessions.minutes.notNull"]),
      ("ends-near-9999", .accepts), ("search-found", .accepts)] },
  { id := "grace-until", about := "sessions.grace_until = expires_at + 300, a required instant"
    old := v1, new := v3, fill := grace
    cases := withExpect ([
      ("model-15-minutes", "a session the model writes", sample),
      ("ends-near-9999", "an expiry one second before the end of the instant range: 300 s later is past it", nearEnd)] ++
      (match graceSearched.1 with
       | some (r, _) => [("search-found", "the bounded search's first row", r)]
       | none => [])) [
      ("model-15-minutes", .accepts), ("ends-near-9999", .refuses ["sessions.grace_until.range"]),
      ("search-found", .refuses ["sessions.grace_until.range"])] }]

#guard fillSetsProblems fillSets == []

def fillsPath : System.FilePath := "exported/parking.fills.json"

def fillsText : String := (fillCasesFile
  "What each backfill of the parking sessions table does to named rows, from Parking.Store.Minutes. Written by `lake exe export`."
  (some "examples/parking-postgres/ParkingStore/Minutes.lean") fillSets).pretty ++ "\n"

def renderRow (r : Row) (cols : List String) : String :=
  ", ".intercalate (cols.map fun c => match r.get c with
    | .int i => s!"{c} = {i}" | .text s => s!"{c} = '{s}'" | .null => s!"{c} = null" | _ => s!"{c} = …")

end Parking.Store.Minutes
