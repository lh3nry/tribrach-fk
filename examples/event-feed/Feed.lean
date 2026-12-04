import Tribrach.Interleave

/-!
# An event feed whose consumer skips an entry

Writers append numbered entries to a feed, and a consumer reads "every
entry after my cursor", then moves its cursor to the last one it read. The
promise: **the consumer never passes an entry**. Every committed entry at
or below the consumer's cursor has been delivered.

One at a time, the model keeps it. The question is what two writers and a
consumer do at the same time.

* **Sequence:** a writer takes the next number from a sequence, then
  inserts its entry and commits. A later number can commit first: the
  consumer reads it, moves its cursor past the earlier number, and when
  that one commits it is never delivered. Nothing fails and the feed has no
  gap, so the entry is just missing downstream.
* **Locked counter:** a writer increments a counter row, which locks it
  until the writer commits. Numbers commit in order, and the search finds
  no race.
-/

open Tribrach Cards

namespace Feed

inductive Op where
  | append | read
  deriving DecidableEq, Repr

/-- The feed as the store holds it. -/
structure State where
  /-- The next number the sequence or counter gives. -/
  next : Nat := 1
  /-- Committed entries' numbers, in commit order. -/
  entries : List Nat := []
  /-- The highest number the consumer has read. -/
  cursor : Nat := 0
  /-- Numbers the consumer has delivered. -/
  seen : List Nat := []
  /-- Whether a writer holds the counter row's lock. -/
  locked : Bool := false
  deriving BEq, Repr

def sorted (xs : List Nat) : List Nat := xs.mergeSort (· ≤ ·)

/-- Entries are rows, so their order doesn't matter, only which exist. -/
def State.norm (s : State) : State := { s with entries := sorted s.entries, seen := sorted s.seen }

/-- The consumer never passes an entry it hasn't delivered. -/
def noneMissed (s : State) : Bool := s.entries.all fun e => e > s.cursor || s.seen.contains e

/-- What a read delivers: committed entries after the cursor. -/
def delivered (s : State) : List Nat := sorted (s.entries.filter (· > s.cursor))

def readAll (s : State) : State :=
  let d := delivered s
  { s with seen := s.seen ++ d, cursor := d.foldl max s.cursor }

/-- One at a time: an append takes the next number and commits it, a read
delivers what's new. -/
abbrev model : Model where
  State := State
  Inv := fun s => noneMissed s = true
  Op := Op
  step
    | .append, s => { s with next := s.next + 1, entries := s.entries ++ [s.next] }
    | .read, s => readAll s

def rules : List (Rule model) := [
  { name := "Appending", plain := "An append commits an entry with the next number."
    applies := fun _ o => o matches .append
    holds := fun b _ a => a.next == b.next + 1 && a.entries == b.entries ++ [b.next] },
  { name := "Reading", plain := "A read delivers every committed entry after the cursor and moves the cursor to the last."
    applies := fun _ o => o matches .read
    holds := fun b _ a => a.cursor ≥ b.cursor && noneMissed a && a.entries == b.entries }]

def bugs : List (Bug model) := [
  { name := "an append reuses the last number", step := fun o s => match o with
      | .append => { s with entries := s.entries ++ [s.next - 1] }
      | o => model.step o s },
  { name := "a read moves the cursor without delivering", step := fun o s => match o with
      | .read => { s with cursor := s.next - 1 }
      | o => model.step o s }]

def list (xs : List Nat) : String := if xs.isEmpty then "none" else ", ".intercalate (xs.map toString)

def showSt (s : State) : String :=
  s!"entries {list (sorted s.entries)}, consumer at {s.cursor} having seen {list (sorted s.seen)}"

def setup : Setup model where
  ops := [.append, .read]
  start := {}
  depth := 2
  same := fun a b => a.norm == b.norm
  showState := showSt
  showOp := fun | .append => "`append`" | .read => "`read`"
  outcomes := [{}, { next := 2 }, { next := 2, entries := [1] }, { next := 2, entries := [1], cursor := 1 },
    { next := 2, entries := [1], cursor := 1, seen := [1] }, { next := 3, entries := [1, 2], cursor := 2, seen := [2] }]
  rules := rules
  bugs := bugs
  text := { start := "an empty feed", reach := "from an empty feed" }

/-! ## Running at the same time -/

/-- Where a write is: about to take a number, or holding one. A read is
one step. -/
abbrev Phase := Option Nat

def takeStep : Op → Option Phase → String
  | .read, _ => "reads the entries after its cursor"
  | _, some none => "takes the next number"
  | .append, some (some n) => s!"inserts entry {n} and commits"
  | _, none => "done"

/-- The sequence: numbers aren't transactional. -/
def sequence : Steps model where
  name := "Sequence"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | .read, some _, s => some (none, readAll s)
    | _, some none, s => some (some (some s.next), { s with next := s.next + 1 })
    | .append, some (some n), s => some (none, { s with entries := s.entries ++ [n] })
    | _, none, _ => none
  showStep := takeStep
  expectProblem := true
  fix := some "Take the number from a counter row updated in the writer's transaction (UPDATE … RETURNING), so the next writer waits for the commit and entries commit in number order."

/-- The locked counter: taking a number locks the row until commit. -/
def lockedCounter : Steps model where
  name := "Locked counter"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | .read, some _, s => some (none, readAll s)
    | _, some none, s => some (some (some s.next), { s with next := s.next + 1, locked := true })
    | .append, some (some n), s => some (none, { s with entries := s.entries ++ [n], locked := false })
    | _, none, _ => none
  waits
    | .read, _, _ => false
    | _, some none, s => s.locked
    | _, _, _ => false
  showStep
    | .read, l => takeStep .read l
    | _, some none => "locks the counter and takes the next number"
    | o, l => takeStep o l

def concurrency : Concurrency model where
  invariants := [("the consumer never passes an entry", noneMissed)]
  width := 3
  variants := [sequence, lockedCounter]

end Feed

namespace Feed

/-! Checks not shown on the page. -/

/-- The counter's lock is never released: the second writer waits forever. -/
def neverUnlocks : Steps model :=
  { lockedCounter with
    name := "never unlocks"
    next := fun
      | .read, some _, s => some (none, readAll s)
      | _, some none, s => some (some (some s.next), { s with next := s.next + 1, locked := true })
      | .append, some (some n), s => some (none, { s with entries := s.entries ++ [n] })
      | _, none, _ => none }

#guard (setup.raceReport concurrency neverUnlocks).races.any (·.kind matches .stuck)

-- Waiting costs no steps: writers on the locked counter finish within a
-- tight step bound.
#guard (setup.raceReport { concurrency with maxSteps := 3 } lockedCounter).races.isEmpty

end Feed
