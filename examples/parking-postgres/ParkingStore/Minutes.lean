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

def renderRow (r : Row) (cols : List String) : String :=
  ", ".intercalate (cols.map fun c => match r.get c with
    | .int i => s!"{c} = {i}" | .text s => s!"{c} = '{s}'" | .null => s!"{c} = null" | _ => s!"{c} = …")

end Parking.Store.Minutes
