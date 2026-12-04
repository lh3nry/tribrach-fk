import Tribrach.Export

/-!
# The model as a live oracle

Committed vectors are a fixed sample. The model is executable, so CI can
ask it about inputs nobody wrote down: generate fresh cases on every run,
have the model compute the expected states, and replay them against the
linked host functions (the differential testing that checks an
implementation against its executable specification on random inputs).

* **Random** (`Oracle.random`): `count` cases from a seed, each a start
  state drawn from the domain and up to `length` operations. CI passes a new
  seed every run (its run id) and prints it, so any failure replays with
  the same seed.
* **Exhaustive** (`Oracle.exhaustive`): where the domain is small, one case
  per start state and operation. A host that matches every case computes
  the model's step on the whole domain (`exhaustive_trace`); when the domain
  holds every state that keeps the model's rules, the tests are then as
  strong as the proof, on those states.

Either way, the guarantee stops at the boundary: the model is proved, the
host code is checked on the inputs replayed.

`Oracle.main codec domain args` gives a command:
`--seed N [--count K] [--length L]` or `--exhaustive`, printing
`tribrach.vectors.v1`, or writing it with `--out PATH`.
-/

namespace Tribrach
namespace Oracle

open Lean Export

/-- The inputs to draw from: start states and operations. -/
structure Domain (m : Model) where
  states : List m.State
  ops : List m.Op

variable {m : Model}

/-- One case per start state and operation. -/
def exhaustive (d : Domain m) : List (Case m) :=
  (d.states.zip (List.range d.states.length)).flatMap fun (s, i) =>
    (d.ops.zip (List.range d.ops.length)).map fun (o, j) =>
      { id := s!"all-{i}-{j}", start := s, ops := [o] }

/-- Every start state and operation in the domain has its case. -/
theorem exhaustive_covers (d : Domain m) (s : m.State) (o : m.Op)
    (hs : s ∈ d.states) (ho : o ∈ d.ops) :
    ∃ c ∈ exhaustive d, c.start = s ∧ c.ops = [o] := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem.mp ho
  obtain ⟨hi, rfl⟩ := hi
  obtain ⟨hj, rfl⟩ := hj
  refine ⟨{ id := s!"all-{i}-{j}", start := d.states[i], ops := [d.ops[j]] }, ?_, rfl, rfl⟩
  simp only [exhaustive, List.mem_flatMap, List.mem_map]
  refine ⟨(d.states[i], i), ?_, (d.ops[j], j), ?_, rfl⟩
  · exact List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
  · exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩

/-- An exhaustive case expects exactly the model's step: a host that
matches it computes `m.step o s`. -/
theorem exhaustive_trace (c : Case m) (s : m.State) (o : m.Op)
    (h : c.start = s ∧ c.ops = [o]) : m.trace c.ops c.start = [m.step o s] := by
  obtain ⟨rfl, hops⟩ := h
  simp [hops, Model.trace]

/-- A small linear congruential generator; enough to spread cases, and
the same seed always gives the same cases. -/
def next (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

def pick {α : Type} (xs : List α) (x : UInt64) : Option α :=
  if xs.isEmpty then none else xs[(x >>> 33).toNat % xs.length]?

/-- Draw one more operation. -/
def addOp (d : Domain m) (acc : List m.Op × UInt64) : List m.Op × UInt64 :=
  let x := next acc.2
  (((pick d.ops x).map (acc.1 ++ [·])).getD acc.1, x)

/-- `count` cases from `seed`, each with up to `length` operations. -/
def random (d : Domain m) (seed : Nat) (count length : Nat) : List (Case m) :=
  let rec cases : Nat → Nat → UInt64 → List (Case m)
    | 0, _, _ => []
    | k + 1, i, x =>
      let x := next x
      let n := (x >>> 33).toNat % (length + 1)
      let (ops, x) := (List.range n).foldl (fun acc _ => addOp d acc) ([], x)
      let x := next x
      match pick d.states x with
      | some s => { id := s!"random-{seed}-{i}", start := s, ops } :: cases k (i + 1) x
      | none => []
  cases count 0 (UInt64.ofNat seed)

/-- `--seed N [--count K] [--length L] | --exhaustive`, then `[--out PATH]`. -/
def main (codec : Codec m) (d : Domain m) (args : List String) : IO UInt32 := do
  let rec opt : List String → String → Option String
    | k :: v :: rest, key => if k == key then some v else opt (v :: rest) key
    | _, _ => none
  let num (key : String) (dflt : Nat) := ((opt args key).bind String.toNat?).getD dflt
  let cases ←
    if args.contains "--exhaustive" then pure (exhaustive d)
    else match (opt args "--seed").bind String.toNat? with
      | some seed => pure (random d seed (num "--count" 200) (num "--length" 6))
      | none => do
        IO.eprintln "usage: oracle --seed N [--count K] [--length L] | --exhaustive [--out PATH]"
        return 2
  let text := (vectors codec cases).render
  match opt args "--out" with
  | some p => IO.FS.writeFile p text; IO.eprintln s!"wrote {cases.length} cases to {p}"
  | none => IO.print text
  return 0

end Oracle
end Tribrach
