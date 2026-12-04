import Ledger
import Tribrach.Evidence

/-!
# The ledger's verification report

`lake exe report` prints it, `--write REPORT.md` writes it and `--json`
prints `tribrach.evidence.v1`. The sequence design's claim is refuted with
the shortest trace; the locked counter's is checked.
-/

open Tribrach Tribrach.Evidence

namespace Ledger

def report : Report where
  title := "Verification report: ledger ids"
  sections := [
    { name := "Rules", claims := ofCards setup },
    { name := "Running at the same time", claims := ofRaces setup concurrency }]

end Ledger

def main (args : List String) : IO UInt32 := Ledger.report.main args
