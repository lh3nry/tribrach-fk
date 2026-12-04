import Tribrach.Interleave

/-!
# A ledger whose ids skip

A ledger numbers its entries 1, 2, 3, …, and auditors rely on it: **ids
never skip.** A missing number means a missing entry. A posting can also
be rejected (the balance check fails, say), and then nothing is written.

One at a time, the model keeps it. The question is what the store does.

* **Sequence:** a posting takes its id from a sequence, then inserts the
  entry and commits, or rolls back if it is rejected. A sequence doesn't
  roll back, so a rejected posting burns its number and the next entry
  skips it. It takes no concurrency at all: one rejection is enough.
* **Locked counter:** the id comes from a counter row updated in the
  posting's transaction. A rollback undoes the update too, and a second
  posting waits for the first one's commit or rollback. The search finds
  no skip.
-/

open Tribrach Cards

namespace Ledger

inductive Op where
  | post | reject
  deriving DecidableEq, Repr

/-- The ledger as the store holds it. -/
structure State where
  /-- The next id the sequence or counter gives. -/
  next : Nat := 1
  /-- Committed entries' ids, in commit order. -/
  ids : List Nat := []
  /-- Whether a posting holds the counter row's lock. -/
  locked : Bool := false
  deriving BEq, Repr

def sorted (xs : List Nat) : List Nat := xs.mergeSort (· ≤ ·)

/-- Entries are rows, so their order doesn't matter, only which exist. -/
def State.norm (s : State) : State := { s with ids := sorted s.ids }

/-- Ids never skip: the committed ids are exactly 1 to the count. -/
def noSkips (s : State) : Bool := sorted s.ids == List.range' 1 s.ids.length

/-- One at a time: a posting writes the next id, a rejection writes
nothing. -/
abbrev model : Model where
  State := State
  Inv := fun s => noSkips s = true
  Op := Op
  step
    | .post, s => { s with next := s.next + 1, ids := s.ids ++ [s.next] }
    | .reject, s => s

def rules : List (Rule model) := [
  { name := "Posting", plain := "A posting writes an entry with the next id."
    applies := fun _ o => o matches .post
    holds := fun b _ a => a.next == b.next + 1 && a.ids == b.ids ++ [b.next] },
  { name := "Rejecting", plain := "A rejected posting writes nothing and uses no id."
    applies := fun _ o => o matches .reject
    holds := fun b _ a => a.next == b.next && a.ids == b.ids }]

def bugs : List (Bug model) := [
  { name := "a rejection burns an id", step := fun o s => match o with
      | .reject => { s with next := s.next + 1 }
      | o => model.step o s },
  { name := "a posting skips an id", step := fun o s => match o with
      | .post => { s with next := s.next + 2, ids := s.ids ++ [s.next + 1] }
      | o => model.step o s }]

def list (xs : List Nat) : String := if xs.isEmpty then "none" else ", ".intercalate (xs.map toString)

def showSt (s : State) : String := s!"ids {list (sorted s.ids)}, next {s.next}"

def setup : Setup model where
  ops := [.post, .reject]
  start := {}
  depth := 2
  same := fun a b => a.norm == b.norm
  showState := showSt
  showOp := fun | .post => "`post`" | .reject => "`reject`"
  outcomes := [{}, { next := 2 }, { next := 2, ids := [1] }, { next := 3, ids := [2] },
    { next := 3, ids := [1, 2] }]
  rules := rules
  bugs := bugs
  text := { start := "an empty ledger", reach := "from an empty ledger" }

/-! ## Running at the same time -/

/-- Where a posting is: about to take an id (`none`), or holding one. -/
abbrev Phase := Option Nat

def takeStep : Op → Option Phase → String
  | _, some none => "takes the next id"
  | .post, some (some n) => s!"inserts entry {n} and commits"
  | .reject, some (some n) => s!"fails its check and rolls back, holding id {n}"
  | _, none => "done"

/-- The sequence: ids aren't transactional. -/
def sequence : Steps model where
  name := "Sequence"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | _, some none, s => some (some (some s.next), { s with next := s.next + 1 })
    | .post, some (some n), s => some (none, { s with ids := s.ids ++ [n] })
    | .reject, some (some _), s => some (none, s)
    | _, none, _ => none
  showStep := takeStep
  expectProblem := true
  fix := some "Take the id from a counter row updated in the posting's transaction (UPDATE … RETURNING), so a rollback gives the id back and the next posting waits for the commit."

/-- The locked counter: taking an id locks the row; a rollback undoes it. -/
def lockedCounter : Steps model where
  name := "Locked counter"
  Local := Option Phase
  sameLocal := (· == ·)
  begin _ := some none
  next
    | _, some none, s => some (some (some s.next), { s with next := s.next + 1, locked := true })
    | .post, some (some n), s => some (none, { s with ids := s.ids ++ [n], locked := false })
    | .reject, some (some n), s => some (none, { s with next := n, locked := false })
    | _, none, _ => none
  waits
    | _, some none, s => s.locked
    | _, _, _ => false
  showStep
    | _, some none => "locks the counter and takes the next id"
    | .reject, some (some n) => s!"fails its check and rolls back, giving id {n} back"
    | o, l => takeStep o l

def concurrency : Concurrency model where
  invariants := [("ids never skip", noSkips)]
  width := 2
  variants := [sequence, lockedCounter]

end Ledger

namespace Ledger

/-! Checks not shown on the page. -/

/-- Run the sequence design's steps for each operation in turn, one after
the other. -/
def oneAtATime (ops : List Op) (s : State) : State :=
  ops.foldl (fun s o =>
    let rec go : Nat → Option Phase → State → State
      | 0, _, s => s
      | k + 1, l, s => match sequence.next o l s with
        | some (l', s') => go k l' s'
        | none => s
    go 3 (sequence.begin o) s) s

-- The sequence skips even one at a time: a rejection, then a posting.
#guard noSkips (oneAtATime [.reject, .post] {}) == false
#guard noSkips (oneAtATime [.post, .post] {})

end Ledger
