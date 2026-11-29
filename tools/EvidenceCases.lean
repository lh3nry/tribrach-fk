import Tribrach.Evidence

/-!
Writes and checks `tests/conformance/evidence.json`: how evidence combines
and how claims are keyed, as `Tribrach.Evidence` does it, so instruments and
CI scripts that write or compare reports agree with core.

From the repository root:

* `lake env lean --run tools/EvidenceCases.lean` checks the committed file;
* `lake env lean --run tools/EvidenceCases.lean write` rewrites it.

`combine` lists every list of up to two levels, and some of three, with
`Level.best` (several pieces for one claim) and `Level.all` (a claim that
needs them all). `reports` are `tribrach.evidence.v1` documents with their
overall level, each claim's key, and the keys used twice.
-/

open Lean (Json)
open Tribrach Evidence

def path : System.FilePath := "tests/conformance/evidence.json"

def levelsJson (ls : List Level) : Json := Json.arr (ls.map (Json.str ·.name)).toArray

def combineCases : List (List Level) :=
  [[]] ++ Level.all_levels.map (fun l => [l]) ++
  Level.all_levels.flatMap (fun a => Level.all_levels.map (fun b => [a, b])) ++
  [[.tested, .refuted, .proved], [.assumed, .checked, .observed], [.proved, .proved, .tested]]

def combineJson (ls : List Level) : Json :=
  Json.mkObj [("pieces", levelsJson ls), ("best", Json.str (Level.best ls).name),
    ("all", Json.str (Level.all ls).name)]

def meters : Contract :=
  { id := ⟨"meters.start"⟩, leanName := "Meters.start", revision := 2, stamp := "0123456789abcdef" }

def seats : Claim :=
  { subject := "Seats", statement := "At most two seats are taken.", level := .checked
    source := "rule cards", scope := some "12 situations, up to 3 actions" }

def tickets : Claim :=
  { subject := "Tickets", statement := "Every ticket has a seat.", level := .tested, source := "vectors (40 cases)" }

def race : Claim :=
  { subject := "Read, then write", statement := "Read, then write: no race between concurrent operations"
    level := .refuted, source := "interleaving search", trace := ["start from 1 seat taken", "book (1): read 1", "book (2): read 1"] }

def reports : List (String × String × Report) := [
  ("empty", "no claims: the report supports everything it says, which is nothing",
    { title := "Nothing yet", sections := [] }),
  ("weakest", "the weakest claim decides the overall level",
    { title := "Rules", sections := [{ name := "Rules", claims := [seats, tickets] }] }),
  ("refuted", "one refutation makes the whole report refuted",
    { title := "Races", sections := [{ name := "Rules", claims := [seats] }, { name := "Running at the same time", claims := [race] }] }),
  ("contract", "a claim tied to a contract is keyed by its id, whatever its section",
    { title := "Contracts", sections := [{ name := "Compatibility", claims := [
      Claim.ofRevision meters { id := ⟨"meters.start"⟩, revision := 2, compat := .checked "theorem `v2_serves_v1`", stamp := some "0123456789abcdef" }] }] }),
  ("stale", "a revision record made at another stamp is unknown",
    { title := "Contracts", sections := [{ name := "Compatibility", claims := [
      Claim.ofRevision meters { id := ⟨"meters.start"⟩, revision := 2, compat := .checked "theorem `v2_serves_v1`", stamp := some "ffffffffffffffff" }] }] }),
  ("same-subject", "the same subject in two sections gives two keys",
    { title := "Two sections", sections := [{ name := "A", claims := [seats] }, { name := "B", claims := [seats] }] }),
  ("duplicate", "two claims about one contract share a key, which a report refuses (TR0601)",
    { title := "Twice", sections := [{ name := "A", claims := [seats.about meters] }, { name := "B", claims := [tickets.about meters] }] }),
  ("provenance", "what produced a printed report",
    { title := "Rules", sections := [{ name := "Rules", claims := [seats] }]
      provenance := some { commit := some "8f3c2a1", core := some "64e8f2ff92502adaf114419ad5b6d21e34d40816", lean := "4.36.0", tools := [("tribrach-go", "0.1.0")] } })]

def reportCase (id about : String) (r : Report) : Json :=
  Json.mkObj [("id", Json.str id), ("about", Json.str about), ("report", r.toJson),
    ("expect", Json.mkObj [("level", Json.str r.level.name),
      ("keys", Json.arr (r.keyed.map (Json.str ·.1)).toArray),
      ("duplicates", Json.arr (r.duplicateKeys.map Json.str).toArray)])]

def file : Json := Json.mkObj [
  ("format", Json.str "tribrach.conformance.evidence.v1"),
  ("about", Json.str "How evidence combines and how claims are keyed. combine: Level.best (a refutation wins, else the strongest piece; unknown with none) and Level.all (the weakest; proved with none). reports: tribrach.evidence.v1 documents with the overall level (Level.all of the claims), each claim's key in order (contract:<id>, else <section>/<subject>) and the keys used more than once. Written by tools/EvidenceCases.lean."),
  ("levels", levelsJson Level.all_levels),
  ("combine", Json.arr (combineCases.map combineJson).toArray),
  ("reports", Json.arr (reports.map fun (i, a, r) => reportCase i a r).toArray)]

def main (args : List String) : IO UInt32 := do
  let text := file.pretty ++ "\n"
  if args == ["write"] then
    IO.FS.writeFile path text
    IO.println s!"wrote {path}: {combineCases.length} combinations, {reports.length} reports"
    return 0
  let current ← IO.FS.readFile path
  if current == text then
    IO.println s!"ok   {path}: matches Tribrach.Evidence"
    return 0
  IO.eprintln s!"{path} is out of date; run `lake env lean --run tools/EvidenceCases.lean write`"
  return 1
