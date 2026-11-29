import Lean
import Tribrach.Contract
import Tribrach.Interleave

/-!
# Evidence and verification reports

Tribrach produces several kinds of evidence: theorems, exhaustive searches,
replayed vectors, conformance runs, findings. A report has to say what each
claim rests on without overstating it, so every report uses one vocabulary,
weakest to strongest:

| Level | Meaning |
| --- | --- |
| `refuted` | A counterexample or failed check exists. It overrides everything else. |
| `unknown` | Nothing establishes the claim. |
| `assumed` | Someone states it; no tool has established it. |
| `observed` | Measured in a running system, at one time. |
| `tested` | Cases passed: vectors, conformance runs, a host's test suite. |
| `checked` | True in every case of a stated, finite scope (a search with a bound). |
| `proved` | A Lean theorem, for every case. |

Contract records keep their own words for compatibility; `Level.ofCompat`
maps them: `checked` (a theorem) is `proved`, `tested` is `tested`,
`declared` is `assumed`, `structural` is `unknown`, `refuted` is `refuted`.

Two rules combine evidence, and both are proved never to strengthen a
claim:

* **Several pieces for one claim** (`Level.best`): a refutation wins,
  otherwise the strongest piece counts. The result is always one of the
  pieces (`best_mem`), so a passing test can't make anything `proved`.
* **A claim that needs several others** (`Level.all`): the weakest one
  decides (`all_le`).

A `Report` holds sections of claims and renders as Markdown, for a pull
request, and as `tribrach.evidence.v1` JSON. `Claim.ofProof` can only be
built from a proof term, so a `proved` claim always has one behind it.
-/

open Lean

namespace Tribrach
namespace Evidence

inductive Level where
  | refuted | unknown | assumed | observed | tested | checked | proved
  deriving DecidableEq, Repr, Inhabited

def Level.rank : Level → Nat
  | .refuted => 0 | .unknown => 1 | .assumed => 2 | .observed => 3
  | .tested => 4 | .checked => 5 | .proved => 6

def Level.name : Level → String
  | .refuted => "refuted" | .unknown => "unknown" | .assumed => "assumed"
  | .observed => "observed" | .tested => "tested" | .checked => "checked" | .proved => "proved"

def Level.all_levels : List Level := [.refuted, .unknown, .assumed, .observed, .tested, .checked, .proved]

def Level.ofCompat : Compat → Level
  | .refuted _ => .refuted
  | .structural => .unknown
  | .declared _ => .assumed
  | .tested _ => .tested
  | .checked _ => .proved

/-- The stronger of two levels; a refutation wins. -/
def Level.max (a b : Level) : Level :=
  if a = .refuted ∨ b = .refuted then .refuted
  else if a.rank ≥ b.rank then a else b

/-- The weaker of two levels. -/
def Level.min (a b : Level) : Level := if a.rank ≤ b.rank then a else b

/-- Several pieces of evidence for one claim. -/
def Level.best : List Level → Level
  | [] => .unknown
  | l :: ls => ls.foldl Level.max l

/-- A claim that needs every one of these. -/
def Level.all : List Level → Level
  | [] => .proved
  | l :: ls => ls.foldl Level.min l

theorem Level.max_mem (a b : Level) : a.max b = a ∨ a.max b = b := by
  unfold Level.max
  by_cases ha : a = .refuted
  · simp [ha]
  · by_cases hb : b = .refuted
    · simp [hb]
    · by_cases h : a.rank ≥ b.rank <;> simp [ha, hb, h]

theorem foldl_max_mem (l : Level) (ls : List Level) :
    ls.foldl Level.max l = l ∨ ls.foldl Level.max l ∈ ls := by
  induction ls generalizing l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (l.max x) with h | h
    · rcases Level.max_mem l x with h' | h'
      · left; rw [h, h']
      · right; left; rw [h, h']
    · right; right; exact h

/-- **Combining never invents evidence.** The level for a claim is always
one of the levels it was given. -/
theorem best_mem (ls : List Level) (h : ls ≠ []) : Level.best ls ∈ ls := by
  match ls, h with
  | l :: ls, _ =>
    rcases foldl_max_mem l ls with h | h
    · simp [Level.best, h]
    · simp [Level.best, h]

theorem foldl_max_refuted (l : Level) (ls : List Level) (h : l = .refuted) :
    ls.foldl Level.max l = .refuted := by
  induction ls generalizing l with
  | nil => simpa
  | cons x xs ih => exact ih _ (by subst h; simp [Level.max])

/-- **A refutation always wins.** -/
theorem best_refuted (ls : List Level) (h : Level.refuted ∈ ls) : Level.best ls = .refuted := by
  match ls with
  | l :: ls =>
    simp only [Level.best]
    induction ls generalizing l with
    | nil => simp at h; simp [h]
    | cons x xs ih =>
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact foldl_max_refuted _ _ (by subst h; simp [Level.max])
      · exact foldl_max_refuted _ _ (by subst h; simp [Level.max])
      · exact ih _ (by simp [h])

theorem foldl_min_le (l : Level) (ls : List Level) :
    (ls.foldl Level.min l).rank ≤ l.rank ∧ ∀ x ∈ ls, (ls.foldl Level.min l).rank ≤ x.rank := by
  induction ls generalizing l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (l.min x)
    have hl : (l.min x).rank ≤ l.rank := by unfold Level.min; split <;> omega
    have hx : (l.min x).rank ≤ x.rank := by unfold Level.min; split <;> omega
    refine ⟨Nat.le_trans h1 hl, fun y hy => ?_⟩
    rcases hy with e | hy
    · subst e; exact Nat.le_trans h1 hx
    · exact h2 y hy

/-- **A conclusion is no stronger than any premise.** -/
theorem all_le (ls : List Level) (x : Level) (hx : x ∈ ls) : (Level.all ls).rank ≤ x.rank := by
  match ls with
  | l :: ls =>
    simp only [Level.all]
    simp only [List.mem_cons] at hx
    rcases hx with h | h
    · subst h; exact (foldl_min_le _ _).1
    · exact (foldl_min_le _ _).2 x h

/-! ## Claims and reports -/

structure Claim where
  /-- What the claim is about: a Lean definition, a contract id, a rule. -/
  subject : String
  /-- The claim, in plain English. -/
  statement : String
  level : Level
  /-- Where the evidence comes from: a theorem, a file and case count, a search. -/
  source : String
  /-- The scope a `checked` or `tested` claim holds in. -/
  scope : Option String := none
  /-- For a refutation: the counterexample, one line per step. -/
  trace : List String := []

/-- A `proved` claim. It takes the proof itself, so it can't be made
without one. -/
def Claim.ofProof (subject statement theorem_ : String) {p : Prop} (_proof : p) : Claim :=
  { subject, statement, level := .proved, source := s!"theorem `{theorem_}`" }

structure Section where
  name : String
  claims : List Claim

structure Report where
  title : String
  sections : List Section

def Report.claims (r : Report) : List Claim := r.sections.flatMap (·.claims)

/-- The level the whole report supports: the weakest claim. -/
def Report.level (r : Report) : Level := Level.all (r.claims.map (·.level))

def Report.render (r : Report) : String :=
  let count (l : Level) := (r.claims.filter (·.level == l)).length
  let summary := Level.all_levels.reverse.filterMap fun l =>
    if count l == 0 then none else some s!"{count l} {l.name}"
  let cell (s : String) := s.replace "|" "\\|"
  let lines := [s!"# {r.title}", "",
    s!"Overall: **{r.level.name}** (the weakest claim decides). {", ".intercalate summary}.", ""] ++
    r.sections.flatMap (fun sec =>
      [s!"## {sec.name}", "", "| Evidence | Claim | Source |", "| --- | --- | --- |"] ++
      sec.claims.map (fun c =>
        s!"| {c.level.name.toUpper} | {cell c.statement} | {cell c.source}{(c.scope.map (fun s => s!" ({cell s})")).getD ""} |") ++
      [""] ++
      (sec.claims.filter (!·.trace.isEmpty)).flatMap (fun c =>
        [s!"**{c.statement}**: counterexample", ""] ++ c.trace.map (fun l => s!"1. {l}") ++ [""])) ++
    ["Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).", ""]
  "\n".intercalate lines

def Claim.toJson (c : Claim) : Json :=
  Json.mkObj ([("subject", Json.str c.subject), ("statement", Json.str c.statement),
    ("level", Json.str c.level.name), ("source", Json.str c.source)] ++
    (c.scope.map (fun s => [("scope", Json.str s)])).getD [] ++
    (if c.trace.isEmpty then [] else [("trace", Json.arr (c.trace.map Json.str).toArray)]))

def Report.toJson (r : Report) : Json :=
  Json.mkObj [("format", "tribrach.evidence.v1"), ("title", Json.str r.title),
    ("level", Json.str r.level.name),
    ("sections", Json.arr (r.sections.map (fun s => Json.mkObj [("name", Json.str s.name),
      ("claims", Json.arr (s.claims.map Claim.toJson).toArray)])).toArray)]

/-- `report [--write PATH | --check PATH | --json]`. The Markdown suits a
pull request's job summary or a single comment. Fails only if writing or
checking fails; a refuted claim is reported, not an error, so the caller
decides. -/
def Report.main (r : Report) (args : List String) : IO UInt32 := do
  let text := r.render
  match args with
  | ["--write", path] =>
    IO.FS.writeFile path text
    IO.println s!"wrote {path}"
    return 0
  | ["--check", path] =>
    let current ← IO.FS.readFile path
    if current == text then
      IO.println s!"{path} is up to date"
      return 0
    IO.println s!"{path} is out of date; run `lake exe report --write {path}`. Expected:"
    IO.print text
    return 1
  | ["--json"] =>
    IO.println r.toJson.pretty
    return 0
  | _ =>
    IO.print text
    return 0

/-! ## Claims from Tribrach's own outputs -/

variable {m : Model}

/-- One claim per rule card: `checked` over the search, `refuted` where the
model breaks it, `unknown` where the rule never applies or never says no. -/
def ofCards (S : Cards.Setup m) : List Claim :=
  S.rules.map fun r =>
    let fs := S.findingsFor r
    let mine := S.mine r
    let level : Level :=
      if fs.any (·.kind == .modelViolation) then .refuted
      else if fs.any (fun f => f.kind == .neverApplies || f.kind == .neverRejects) then .unknown
      else .checked
    let trace := (mine.filter (fun c => !(r.holds c.1 c.2 (m.step c.2 c.1)))).take 1 |>.map fun c =>
      s!"from {S.showState c.1}, {S.showOp c.2} gives {S.showState (m.step c.2 c.1)}"
    { subject := r.name, statement := r.plain, level, source := "rule cards"
      scope := some s!"{mine.length} situations, up to {S.depth} actions"
      trace := if level == .refuted then trace else [] }

/-- One claim per way of running: `checked` that no interleaving races, or
`refuted` with the shortest trace. -/
def ofRaces (S : Cards.Setup m) (C : Cards.Concurrency m) : List Claim :=
  (S.raceReports C).map fun r =>
    match r.races.head? with
    | none =>
      { subject := r.variant, statement := s!"{r.variant}: no race between concurrent operations"
        level := .checked, source := "interleaving search"
        scope := some s!"{r.starts} start states, {C.width} operations at once, {r.visited} situations" }
    | some x =>
      let names := x.ops.map S.showOp
      { subject := r.variant, statement := s!"{r.variant}: no race between concurrent operations"
        level := .refuted, source := "interleaving search"
        scope := some s!"{r.starts} start states, {C.width} operations at once"
        trace := s!"start from {S.showState x.start}" ::
          x.trace.map (fun (k, l) => s!"{(names[k]?).getD "?"} ({k + 1}): {l}") ++
          [s!"ends in {S.showState x.final}: {x.kind.text}"] }

end Evidence
end Tribrach
