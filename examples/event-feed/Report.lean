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

end Feed

def main (args : List String) : IO UInt32 := Feed.report.main args
