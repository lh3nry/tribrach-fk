import Charge
import Tribrach.Evidence

/-!
# The retried payment's verification report

`lake exe report` prints it, `--write REPORT.md` writes it and `--json`
prints `tribrach.evidence.v1`. The check-then-insert design's claim is
refuted with the shortest interleaving; the unique key's is checked.
-/

open Tribrach Tribrach.Evidence

namespace Charge

def report : Report where
  title := "Verification report: retried payment"
  sections := [
    { name := "Rules", claims := ofCards setup },
    { name := "Running at the same time", claims := ofRaces setup concurrency }]

end Charge

def main (args : List String) : IO UInt32 := Charge.report.main args
