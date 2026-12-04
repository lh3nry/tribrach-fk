import Counter
import Tribrach.Export
import Tribrach.Oracle

/-!
# Example: exporting a manifest and replay vectors

The exporter a project writes once. It names the host symbols that implement
`Counter.counterStep`, stamps the definition, and writes replay vectors for
the counter with `max = 3`. Instruments read only the exported files.

`#tribrach_export bundle` at the end writes them into `exported/` whenever
this module is compiled, so `lake build` keeps them current: change anything
`Counter.counterStep` depends on and the next build moves its stamp, updates
`exported/tribrach.graph.json`, and lists what to re-check, and why, in
`exported/tribrach.refresh.json`.
-/

open Lean Tribrach Tribrach.Export Counter

namespace CounterExport

def model : Model := counter 3

def manifest : Manifest :=
  { package := "counter",
    links := [
      link (lean% Counter.counterStep) InstrumentId.go "example.com/counter.Step",
      link (lean% Counter.counterStep) InstrumentId.swift "Counter.step(_:in:max:)" ] }

/-- States are numbers; operations are `{"op": name}` objects. -/
def codec : Codec model where
  model := "counter.v1"
  encodeState := fun (n : Nat) => toJson n
  encodeOp := fun (o : CounterOp) =>
    match o with
    | CounterOp.incr => Json.mkObj [("op", Json.str "incr")]
    | CounterOp.reset => Json.mkObj [("op", Json.str "reset")]

def cases : List (Case model) :=
  [ { id := "climb-to-max", start := (0 : Nat),
      ops := [CounterOp.incr, CounterOp.incr, CounterOp.incr, CounterOp.incr] },
    { id := "reset-then-climb", start := (3 : Nat),
      ops := [CounterOp.reset, CounterOp.incr] },
    { id := "no-ops", start := (2 : Nat), ops := [] } ]

/-- Every state in these vectors keeps the counter's rule, so a host that
matches them never holds a count above `max`. -/
theorem vectors_keep_rule (ops : List model.Op) (s : model.State) (h : model.Inv s) :
    ∀ x ∈ model.trace ops s, model.Inv x :=
  model.trace_preserves (counter_preserves 3) ops s h

/-! ## The model as a live oracle

The counter with `max = 3` has four valid states and two operations, so
`exported/counter.all.vectors.json` holds every one of the eight cases. A
host step that matches them all agrees with `Counter.counterStep` on every
state that keeps the rule: on that domain the replay is as strong as the
proof. `lake exe oracle --seed N` draws fresh random cases from the same
domain for CI to replay on every run. -/

def domain : Oracle.Domain model :=
  { states := ([0, 1, 2, 3] : List Nat), ops := [CounterOp.incr, CounterOp.reset] }

/-- The domain holds every state that keeps the counter's rule. -/
theorem domain_complete (n : Nat) (h : model.Inv n) : n ∈ domain.states := by
  have h' : n ≤ 3 := h
  show n ∈ ([0, 1, 2, 3] : List Nat)
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- So a host that matches every exhaustive case computes the model's step
on every valid state and operation. -/
theorem exhaustive_complete (n : Nat) (o : CounterOp) (h : model.Inv n) :
    ∃ c ∈ Oracle.exhaustive domain, c.start = n ∧ c.ops = [o] ∧
      model.trace c.ops c.start = [model.step o n] := by
  obtain ⟨c, hc, hs⟩ := Oracle.exhaustive_covers domain n o (domain_complete n h)
    (by show o ∈ ([CounterOp.incr, CounterOp.reset] : List CounterOp); cases o <;> simp)
  exact ⟨c, hc, hs.1, hs.2, Oracle.exhaustive_trace c n o hs⟩

end CounterExport

namespace CounterExport

def bundle : Bundle :=
  { manifest, manifestPath := "exported/counter.manifest.json",
    files := [(vectors codec cases).file "exported/counter.vectors.json",
              (vectors codec (Oracle.exhaustive domain)).file "exported/counter.all.vectors.json"] }

end CounterExport

#tribrach_export CounterExport.bundle
