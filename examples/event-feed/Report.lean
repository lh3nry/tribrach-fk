import Feed
import Tribrach.Evidence

/-!
# The event feed's verification report

`lake exe report` prints it, `--write REPORT.md` writes it and `--json`
prints `tribrach.evidence.v1`. The sequence design's claim is refuted with
the shortest interleaving; the locked counter's is checked.
-/

open Tribrach Tribrach.Evidence

namespace Feed

def report : Report where
  title := "Verification report: event feed"
  sections := [
    { name := "Rules", claims := ofCards setup },
    { name := "Running at the same time", claims := ofRaces setup concurrency }]

/-- The report before a pull request that adds the sequence design: only
the locked counter is searched. `pr/comment.md` is what the PR check posts
on that pull request. -/
def baseReport : Report :=
  { report with sections := report.sections.map fun s =>
      if s.name == "Running at the same time" then
        { s with claims := ofRaces setup { concurrency with variants := [lockedCounter] } }
      else s }

end Feed

/-- `lake exe report` as usual; `--base-json` prints the report from before
the sequence design. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | ["--base-json"] => do IO.println Feed.baseReport.toJson.pretty; return 0
  | _ => Feed.report.main args
