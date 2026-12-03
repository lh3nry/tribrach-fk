import Tribrach.Table

/-!
# Can a backfill fill a new column?

A schema change that adds a required or checked column needs a value for
every row already stored. A backfill computes it from each row's other
columns. That only works if the computed value passes the new column's
checks for **every** row the old table can hold: when the new rule is
stricter than anything the old table enforced, some stored row may have no
acceptable value, and no backfill process, however careful, can fix that.

* `Expr`: an integer expression over a row's columns, the computed value.
  Division truncates toward zero, as SQL integer division does; a `null`
  input gives `null`.
* `Fill`: the column and its expression; `Fill.apply` is what a backfill
  writes into one row.
* `Conforms old new fill`: every row that passes the old table's checks
  passes the new table's checks once filled. `ConformsOn P` restricts it to
  rows with property `P`, such as the rows a model can produce.
* `conformsOn_of_column`: when the new table is the old one plus checks on
  the filled column only, conformance is just a statement about the
  expression's value.
* `Fill.search`: a bounded search for a row that passes the old checks but
  not the new ones, trying each read column's boundary values. A row it
  finds is a counterexample; finding none is `checked`, not `proved`.

Only column checks are compared here. Keys and foreign keys are unchanged
by a fill that doesn't write a key column.
-/

namespace Tribrach.Table

open Lean

/-- An integer expression over a row's columns. -/
inductive Expr where
  | col (c : String)
  | lit (i : Int)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  /-- Truncating division by a positive constant, as SQL's integer `/`. -/
  | div (a : Expr) (n : Nat)
  | max (a b : Expr)
  | min (a b : Expr)
  deriving Repr, Inhabited

def Expr.eval (r : Row) : Expr → Value
  | .col c => match r.get c with
    | .int i => .int i
    | _ => .null
  | .lit i => .int i
  | .add a b => bin (· + ·) (a.eval r) (b.eval r)
  | .sub a b => bin (· - ·) (a.eval r) (b.eval r)
  | .mul a b => bin (· * ·) (a.eval r) (b.eval r)
  | .div a n => match a.eval r with
    | .int i => if n = 0 then .null else .int (i.tdiv n)
    | _ => .null
  | .max a b => bin Max.max (a.eval r) (b.eval r)
  | .min a b => bin Min.min (a.eval r) (b.eval r)
where
  bin (op : Int → Int → Int) : Value → Value → Value
    | .int x, .int y => .int (op x y)
    | _, _ => .null

/-- The columns an expression reads, in order, without repeats. -/
def Expr.cols : Expr → List String
  | .col c => [c]
  | .lit _ => []
  | .add a b | .sub a b | .mul a b | .max a b | .min a b => (a.cols ++ b.cols).eraseDups
  | .div a _ => a.cols

def Expr.toJson : Expr → Json
  | .col c => Json.mkObj [("col", c)]
  | .lit i => Json.mkObj [("lit", i)]
  | .add a b => Json.mkObj [("op", "add"), ("args", Json.arr #[a.toJson, b.toJson])]
  | .sub a b => Json.mkObj [("op", "sub"), ("args", Json.arr #[a.toJson, b.toJson])]
  | .mul a b => Json.mkObj [("op", "mul"), ("args", Json.arr #[a.toJson, b.toJson])]
  | .div a n => Json.mkObj [("op", "div"), ("args", Json.arr #[a.toJson, Json.mkObj [("lit", n)]])]
  | .max a b => Json.mkObj [("op", "max"), ("args", Json.arr #[a.toJson, b.toJson])]
  | .min a b => Json.mkObj [("op", "min"), ("args", Json.arr #[a.toJson, b.toJson])]

def Expr.render : Expr → String
  | .col c => c
  | .lit i => toString i
  | .add a b => s!"({a.render} + {b.render})"
  | .sub a b => s!"({a.render} - {b.render})"
  | .mul a b => s!"({a.render} * {b.render})"
  | .div a n => s!"({a.render} / {n})"
  | .max a b => s!"max({a.render}, {b.render})"
  | .min a b => s!"min({a.render}, {b.render})"

theorem Expr.eval.bin_cases (op : Int → Int → Int) (x y : Value) :
    Expr.eval.bin op x y = .null ∨ ∃ i, Expr.eval.bin op x y = .int i := by
  unfold Expr.eval.bin; split <;> simp

/-- An expression's value is `null` or an integer, never JSON. -/
theorem Expr.eval_cases (r : Row) : (e : Expr) → e.eval r = .null ∨ ∃ i, e.eval r = .int i
  | .col c => by simp only [Expr.eval]; split <;> simp
  | .lit i => by simp [Expr.eval]
  | .add .. | .sub .. | .mul .. | .max .. | .min .. => Expr.eval.bin_cases _ _ _
  | .div a n => by simp only [Expr.eval]; split <;> (try split) <;> simp

/-- A column a backfill fills, and how. -/
structure Fill where
  col : String
  expr : Expr
  deriving Repr

/-- The row a backfill writes: the filled column set, the rest unchanged. -/
def Fill.apply (fl : Fill) (r : Row) : Row := (fl.col, fl.expr.eval r) :: r.filter (·.1 != fl.col)

def Fill.toJson (fl : Fill) : Json := Json.mkObj [("col", fl.col), ("expr", fl.expr.toJson)]

/-- A row passes every column check of the table. -/
def valid (t : Table) (r : Row) : Bool := t.checks.all (·.holds r)

/-- The table's checks the row fails. -/
def failing (t : Table) (r : Row) : List Check := t.checks.filter (!·.holds r)

/-- Every row with property `P` that passes the old table's checks passes
the new table's once filled. -/
def ConformsOn (P : Row → Prop) (old new : Table) (fl : Fill) : Prop :=
  ∀ r, P r → valid old r = true → valid new (fl.apply r) = true

/-- The fill works for every row the old table can hold. -/
def Conforms (old new : Table) (fl : Fill) : Prop := ConformsOn (fun _ => True) old new fl

theorem Fill.get_self (fl : Fill) (r : Row) : (fl.apply r).get fl.col = fl.expr.eval r := by
  simp only [Fill.apply, Row.get, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
  rcases Expr.eval_cases r fl.expr with h | ⟨i, h⟩ <;> rw [h]

theorem find?_filter_ne (l : Row) (a c : String) (h : c ≠ a) :
    (l.filter (·.1 != a)).find? (·.1 == c) = l.find? (·.1 == c) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = c
    · subst hx
      simp [h]
    · have hxc : (x.1 == c) = false := by simpa using hx
      have hcons : (x :: xs).find? (·.1 == c) = xs.find? (·.1 == c) := by
        rw [List.find?_cons, hxc]
      rw [hcons, ← ih]
      by_cases hxa : x.1 = a
      · have hf : (x.1 != a) = false := by simp [hxa]
        simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]
      · have hf : (x.1 != a) = true := by simp [hxa]
        simp only [List.filter_cons, hf, ↓reduceIte, List.find?_cons, hxc]

theorem Fill.get_other (fl : Fill) (r : Row) (c : String) (h : c ≠ fl.col) :
    (fl.apply r).get c = r.get c := by
  have hne : (fl.col == c) = false := by simp; exact fun e => h e.symm
  simp only [Fill.apply, Row.get, List.find?_cons, hne]
  rw [find?_filter_ne r fl.col c h]

/-- **Conformance is about the expression's value**: when the new table
adds checks only on the filled column, and the old checks don't read it,
a fill conforms on `P` exactly when the expression's value passes the new
checks on every such row. -/
theorem conformsOn_of_column (P : Row → Prop) (old new : Table) (fl : Fill) (cs : List Check)
    (hnew : new.checks = old.checks ++ cs)
    (hold : ∀ c ∈ old.checks, c.col ≠ fl.col)
    (hcs : ∀ c ∈ cs, c.col = fl.col)
    (hval : ∀ r, P r → valid old r = true → ∀ c ∈ cs, c.holdsOn (fl.expr.eval r) = true) :
    ConformsOn P old new fl := by
  intro r hp hv
  simp only [valid, hnew, List.all_append, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hv' := List.all_eq_true.mp hv c hc
    simp only [Check.holds] at hv' ⊢
    rw [Fill.get_other fl r c.col (hold c hc)]
    exact hv'
  · simp only [Check.holds, hcs c hc, Fill.get_self]
    exact hval r hp hv c hc

/-! ## Searching for a row with no acceptable value -/

/-- Boundary values for an integer column, from its checks: each bound and
its neighbours inside the range, and zero when it's in range. -/
def boundaryValues (t : Table) (c : String) : List Int :=
  let ranges := t.checks.filterMap fun
    | .range c' lo hi => if c' == c then some (lo, hi) else none
    | _ => none
  let lo := (ranges.filterMap (·.1)).max?
  let hi := (ranges.filterMap (·.2)).min?
  let inRange (i : Int) := lo.all (· ≤ i) && hi.all (i ≤ ·)
  let pts := lo.toList.flatMap (fun l => [l, l + 1]) ++ hi.toList.flatMap (fun h => [h - 1, h]) ++ [0, 1, -1]
  (pts.filter inRange).eraseDups

/-- A row with these values set. -/
def setAll (base : Row) (vals : List (String × Value)) : Row :=
  vals ++ base.filter (fun (k, _) => !vals.any (·.1 == k))

/-- Every combination of boundary values for the columns the fill reads,
on top of `base` (a row the old table accepts). -/
def Fill.candidates (old : Table) (fl : Fill) (base : Row) : List Row :=
  let combos := fl.expr.cols.foldr (fun c acc =>
    (boundaryValues old c).flatMap fun v => acc.map ((c, Value.int v) :: ·)) [[]]
  combos.map (setAll base)

/-- The first candidate row the old table accepts and the new one refuses
once filled, with the new checks it fails, and how many rows were tried. -/
def Fill.search (old new : Table) (fl : Fill) (base : Row) : Option (Row × List Check) × Nat :=
  let rows := fl.candidates old base
  let found := rows.findSome? fun r =>
    if valid old r then
      let fs := failing new (fl.apply r)
      if fs.isEmpty then none else some (r, fs)
    else none
  (found, rows.length)

/-! ## Fill cases: `tribrach.fill-cases.v1`

Named rows with what a fill does to them: whether the old table accepts
the row (and which checks it fails), the computed value, and whether the
new table accepts the filled row (and which checks it fails). A store runs
the same cases (insert into the old table, fill, add the new checks) and
must agree; a change to the model, the tables or the expression shows up as
a changed file. -/

/-- What a case is for, declared by its author: the filled row is accepted,
or refused for exactly these checks. It is checked against what the fill
computes, so a case meant to fail can't quietly start passing when the
file is regenerated. -/
inductive Expect where
  | accepts
  | refuses (checks : List String)

def Expect.toJson : Expect → Json
  | .accepts => Json.mkObj [("accepts", Json.bool true)]
  | .refuses cs => Json.mkObj [("refuses", Json.arr (cs.map Json.str).toArray)]

def Expect.render : Expect → String
  | .accepts => "accepts"
  | .refuses cs => s!"refuses {cs}"

structure FillCase where
  id : String
  about : String
  row : Row
  expect : Expect

/-- One fill, its tables and its cases. -/
structure FillSet where
  id : String
  about : String
  old : Table
  new : Table
  fill : Fill
  cases : List FillCase

def failingIds (t : Table) (r : Row) : List String := (failing t r).map (·.id t.name)

private def verdictJson (t : Table) (r : Row) : Json :=
  Json.mkObj [("accepts", Json.bool (valid t r)), ("fails", Json.arr ((failingIds t r).map Json.str).toArray)]

def FillSet.outcome (s : FillSet) (r : Row) : Json :=
  Json.mkObj [("old", verdictJson s.old r), ("value", (s.fill.expr.eval r).toJson),
    ("new", verdictJson s.new (s.fill.apply r))]

def FillSet.toJson (s : FillSet) : Json := Json.mkObj [
  ("id", Json.str s.id), ("about", Json.str s.about),
  ("old", Table.toJson s.old), ("new", Table.toJson s.new), ("fill", s.fill.toJson),
  ("cases", Json.arr (s.cases.map fun c => Json.mkObj [("id", Json.str c.id), ("about", Json.str c.about),
    ("row", rowToJson c.row), ("expect", c.expect.toJson), ("outcome", s.outcome c.row)]).toArray)]

/-- Does the fill do what the case declares? -/
def FillSet.meets (s : FillSet) (c : FillCase) : Bool :=
  let filled := s.fill.apply c.row
  match c.expect with
  | .accepts => valid s.new filled
  | .refuses cs => failingIds s.new filled == cs

/-- What makes a set unusable: repeated case ids, a fill column the new
table doesn't have, an expression reading a column the old table doesn't
have, or a case whose declared expectation the fill doesn't meet. -/
def FillSet.problems (s : FillSet) : List String :=
  let ids := s.cases.map (·.id)
  (if ids.eraseDups.length != ids.length then [s!"{s.id}: case ids repeat"] else []) ++
  (if s.new.columns.any (·.name == s.fill.col) then [] else [s!"{s.id}: the new table has no column {s.fill.col}"]) ++
  (s.fill.expr.cols.filter (fun c => !s.old.columns.any (·.name == c))).map
    (fun c => s!"{s.id}: the old table has no column {c}") ++
  (s.cases.filter (!s.meets ·)).map (fun c =>
    s!"{s.id}/{c.id}: expected the new table {c.expect.render}, got fails {failingIds s.new (s.fill.apply c.row)}")

def fillCasesFile (about : String) (source : Option String) (sets : List FillSet) : Json :=
  Json.mkObj ([("format", Json.str "tribrach.fill-cases.v1"), ("about", Json.str about)] ++
    (source.map fun s => [("source", Json.str s)]).getD [] ++
    [("fills", Json.arr (sets.map FillSet.toJson).toArray)])

def fillSetsProblems (sets : List FillSet) : List String :=
  let ids := sets.map (·.id)
  (if ids.eraseDups.length != ids.length then ["fill ids repeat"] else []) ++ sets.flatMap (·.problems)

/-! ## Evaluator cases

Each constructor, `null` propagation, division by zero, and truncation
toward zero on negatives (SQL's `-90 / 60` is `-1`; Lean's `Int` `/`
would give `-2`). A store's rendering of `Expr` must agree with these. -/

section
private def r0 : Row := [("a", .int 7), ("b", .int (-90)), ("t", .text "x"), ("j", .json Json.null)]

#guard (Expr.col "a").eval r0 == .int 7
#guard (Expr.col "missing").eval r0 == .null
#guard (Expr.col "t").eval r0 == .null
#guard (Expr.col "j").eval r0 == .null
#guard (Expr.lit (-3)).eval r0 == .int (-3)
#guard (Expr.add (.col "a") (.lit 5)).eval r0 == .int 12
#guard (Expr.sub (.col "a") (.col "b")).eval r0 == .int 97
#guard (Expr.mul (.col "a") (.col "b")).eval r0 == .int (-630)
#guard (Expr.div (.col "a") 2).eval r0 == .int 3
#guard (Expr.div (.col "b") 60).eval r0 == .int (-1)
#guard (Expr.div (.lit 90) 60).eval r0 == .int 1
#guard (Expr.div (.col "a") 0).eval r0 == .null
#guard (Expr.max (.col "a") (.col "b")).eval r0 == .int 7
#guard (Expr.min (.col "a") (.col "b")).eval r0 == .int (-90)
#guard (Expr.add (.col "a") (.col "missing")).eval r0 == .null
#guard (Expr.max (.col "missing") (.lit 1)).eval r0 == .null
#guard (Expr.div (.col "missing") 60).eval r0 == .null
#guard (Expr.add (.col "a") (.mul (.col "b") (.col "a"))).cols == ["a", "b"]
#guard (Expr.min (.lit 240) (.max (.lit 1) (.div (.col "a") 60))).render == "min(240, max(1, (a / 60)))"
#guard (Expr.div (.col "a") 60).toJson ==
  Json.mkObj [("op", "div"), ("args", Json.arr #[Json.mkObj [("col", "a")], Json.mkObj [("lit", 60)]])]
#guard (({ col := "a", expr := .lit 1 } : Fill).apply r0).get "a" == .int 1
#guard (({ col := "a", expr := .lit 1 } : Fill).apply r0).get "b" == .int (-90)
#guard (({ col := "a", expr := .lit 1 } : Fill).apply r0).length == r0.length
end

end Tribrach.Table
