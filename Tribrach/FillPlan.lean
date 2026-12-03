import Tribrach.Conform
import Tribrach.StorePlanGen
import Tribrach.Finding

/-!
# Run plans from fill cases

`fillPlanOf` turns fill sets (`Tribrach.Table.FillSet`, as in
`tests/conformance/fill.json`) into a run plan for one store, using the
dialect's `fills` templates. A runner then asks a real server the question
`Tribrach.Conform` answers in Lean: does this backfill's value pass the new
column's checks for this row?

The sets in one plan share their old table, which the plan's setup creates
without foreign keys (a fill only reads the row). Each case, on a fresh copy:

1. inserts the row into the old table; if core's old table refuses it, the
   store must too, as in `planOf`, and the case ends there;
2. adds the new column with no constraints and runs the fill as one UPDATE;
3. reads the column back: it must be `Expr.eval` of the row. This is where a
   store's arithmetic, truncation and nulls meet core's;
4. with the dialect's `counts`, before step 2, runs the read-only count
   and sample queries a finding gives (`countQueries`): the row counts as
   failing exactly when core's new table refuses it once filled;
5. adds the new column's checks one at a time, in the new table's order: a
   check the value passes must be added, and the first one it fails must be
   refused with the code and constraint the dialect reports for it, ending
   the case. A check the dialect leaves to the app has no statement.

The new table must be the old one plus checks on the filled column only
(the shape `conformsOn_of_column` covers).
-/

namespace Tribrach
namespace StoreDialect

open Lean (Json)
open Table (Fill FillSet FillCase Row Value Check)

/-- The store's spelling of an expression. A negative literal is
parenthesized, so `a - -5` can't become a comment. -/
def exprSql (d : StoreDialect) (f : FillSql) : Table.Expr → String
  | .col c => d.ident.apply c
  | .lit i => if i < 0 then s!"({i})" else toString i
  | .add a b => fill f.add [("a", exprSql d f a), ("b", exprSql d f b)]
  | .sub a b => fill f.sub [("a", exprSql d f a), ("b", exprSql d f b)]
  | .mul a b => fill f.mul [("a", exprSql d f a), ("b", exprSql d f b)]
  | .div a n => if n = 0 then f.null else fill f.div [("a", exprSql d f a), ("n", toString n)]
  | .max a b => fill f.max [("a", exprSql d f a), ("b", exprSql d f b)]
  | .min a b => fill f.min [("a", exprSql d f a), ("b", exprSql d f b)]

/-- The old table as the plan creates it: no foreign keys. -/
def fillBase (t : Table) : Table := { t with foreignKeys := [] }

/-- The new table's checks on the filled column. Throws unless the new
table is the old one plus those. -/
def newChecks (s : FillSet) : Except String (List Check) := do
  let extra := s.new.checks.drop s.old.checks.length
  let ids (cs : List Check) := cs.map (·.id s.old.name)
  if ids (s.new.checks.take s.old.checks.length) != ids s.old.checks then
    throw s!"{s.id}: the new table's checks don't start with the old table's"
  if extra.any (·.col != s.fill.col) then
    throw s!"{s.id}: the new table adds checks on columns other than {s.fill.col}"
  return extra

/-- The ordering term for a key column. -/
def orderOf (d : StoreDialect) (t : Table) (k : String) : String :=
  let tmpl := if (t.columns.find? (·.name == k)).any (·.kind == .text) then d.templates.orderText
    else d.templates.orderBy
  fill tmpl [("column", d.ident.apply k)]

/-- SQL that is true for a row the fill can't fill: the value it would get
fails one of the new column's checks. A check the app enforces can't be
counted in the store, so a set with one is refused. -/
def failingSql (d : StoreDialect) (f : FillSql) (cs : CountSql) (s : FillSet) : Except String String := do
  let target := fillBase s.new
  let (_, _, app) ← d.renderTable target
  let v := exprSql d f s.fill.expr
  let parts ← (← newChecks s).mapM fun ch => do
    if app.contains (ch.id target.name) then
      throw s!"{s.id}: {ch.id target.name} is enforced by the app, so the store can't count it"
    match ch with
    | .notNull _ => pure (fill cs.isNull [("value", v)])
    | _ => pure (fill cs.fails [("check", ← d.checkExprOn ch v)])
  -- No new checks: no row can fail.
  if parts.isEmpty then return d.templates.boolFalse
  return cs.disj.intercalate parts

/-- The columns a sample shows: the old table's key, then the columns the
fill reads. -/
def sampleCols (s : FillSet) : List String := (s.old.primaryKey ++ s.fill.expr.cols).eraseDups

/-- The read-only count and sample queries for a fill on the old table. -/
def countQueries (d : StoreDialect) (s : FillSet) (n : Nat := 10) : Except String Finding.Queries := do
  let f ← need "fills" d.fills
  let cs ← need "counts" d.counts
  let failing ← d.failingSql f cs s
  let base := fillBase s.old
  let q := d.ident.apply
  return {
    count := fill cs.count [("table", q base.name), ("failing", failing)]
    sample := fill cs.sample [("table", q base.name), ("failing", failing),
      ("columns", d.templates.listSep.intercalate ((sampleCols s).map q)),
      ("order", d.templates.listSep.intercalate (base.primaryKey.map (d.orderOf base))), ("n", toString n)] }

/-- The statements a fill runs as a remedy: add the column, then fill it. -/
def remedySql (d : StoreDialect) (s : FillSet) (fl : Fill) : Except String (List String) := do
  let f ← need "fills" d.fills
  let some col := s.new.columns.find? (·.name == fl.col) | throw s!"{s.id}: the new table has no column {fl.col}"
  let q := d.ident.apply
  return [fill f.addColumn [("table", q s.old.name), ("column", q col.name), ("type", d.typeOf col.kind)],
    fill f.update [("table", q s.old.name), ("column", q col.name), ("expr", exprSql d f fl.expr)]]

/-- One fill case as a plan case. With count queries, the case also counts
the row before the column is added: `failing` must be 1 exactly when the
filled row fails the new checks, and the sample must show it. -/
def fillCaseOf (d : StoreDialect) (f : FillSql) (old : Rendered) (s : FillSet) (c : FillCase) :
    Except String StorePlan.Case := do
  let id := s!"{s.id}.{c.id}"
  let about := c.about
  let base := fillBase s.old
  let q := d.ident.apply
  -- 1. The row, as `planOf` would insert it.
  let ins ← d.caseOf [base] old id about [.insert base.name c.row]
  let some insStep := ins.steps.head? | throw s!"{id}: no insert step"
  if !(Table.valid s.old c.row) then return ins
  -- Counted before the change, when the dialect can.
  let fails := !(Table.valid s.new (s.fill.apply c.row))
  let counted ← match d.counts with
    | none => pure []
    | some _ => do
      let qs ← d.countQueries s
      let shown := Json.mkObj ((sampleCols s).map fun k => (k, valueJson (c.row.get k)))
      pure [{ action := .sql qs.count, expect := .rows [Json.mkObj [("rows", Lean.toJson (1 : Nat)),
          ("failing", Lean.toJson (if fails then 1 else 0 : Nat))]] },
        ({ action := .sql qs.sample, expect := .rows (if fails then [shown] else []) } : StorePlan.Step)]
  -- 2. The column and the fill.
  let some col := s.new.columns.find? (·.name == s.fill.col)
    | throw s!"{id}: the new table has no column {s.fill.col}"
  let target := fillBase s.new
  let (_, names, app) ← d.renderTable target
  let v := s.fill.expr.eval c.row
  let addCol : StorePlan.Step := { action := .sql (fill f.addColumn
    [("table", q base.name), ("column", q col.name), ("type", d.typeOf col.kind)]) }
  let upd : StorePlan.Step := { action := .sql (fill f.update
    [("table", q base.name), ("column", q col.name), ("expr", exprSql d f s.fill.expr)]) }
  -- 3. The value read back.
  let order := d.templates.listSep.intercalate (base.primaryKey.map (d.orderOf base))
  let selSql := fill d.templates.select [("table", q base.name), ("columns", q col.name), ("order", order)]
  let sel : StorePlan.Step := { action := .sql selSql, expect := .rows [Json.mkObj [(col.name, valueJson v)]] }
  -- 4. The new checks, until the first the value fails.
  let rendered : Rendered := ⟨[], names, app⟩
  let mut checks : List StorePlan.Step := []
  for ch in ← newChecks s do
    let cid := ch.id target.name
    if app.contains cid then continue
    let stmt ← match ch with
      | .notNull c => pure (fill f.setNotNull [("table", q base.name), ("column", q c)])
      | _ => do
        let some n := names.find? fun n => n.kind == "check" && n.refusals.contains ⟨"check", cid⟩
          | throw s!"{id}: no constraint name for {cid}"
        pure (fill f.addCheck [("table", q base.name), ("name", q n.name), ("expr", ← d.checkExpr ch)])
    if ch.holdsOn v then
      checks := checks ++ [{ action := .sql stmt }]
    else
      let ref : Table.Refusal := ⟨"check", cid⟩
      let some (code, constraint) := d.reportFor rendered "any" target.name ref
        | throw s!"{id}: dialect {d.id} has no report for check {cid}"
      return { id, about, steps := [insStep] ++ counted ++ [addCol, upd, sel] ++ checks ++
        [{ action := .sql stmt, expect := .refused ref code constraint }] }
  return { id, about, steps := [insStep] ++ counted ++ [addCol, upd, sel] ++ checks }

/-- A run plan for fill sets on one store. The sets must share their old
table. -/
def fillPlanOf (d : StoreDialect) (sets : List FillSet) (claim : StorePlan.ClaimSpec)
    (source : Option String := none) : Except String StorePlan.Plan := do
  let f ← need "fills" d.fills
  let some first := sets.head? | throw "no fill sets"
  if sets.any (fun s => (Table.Table.toJson s.old).compress != (Table.Table.toJson first.old).compress) then
    throw "the fill sets in one plan must share their old table"
  let old ← d.render [fillBase first.old]
  let cs ← sets.flatMapM fun s => s.cases.mapM (d.fillCaseOf f old s)
  return { store := d.store, dialect := d.id, servers := d.servers, source, claim, setup := old.setup, cases := cs }

end StoreDialect
end Tribrach
