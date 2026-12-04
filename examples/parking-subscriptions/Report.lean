import Subscription
import Tribrach.Evidence

/-!
# The subscription's verification report

`lake exe report` prints it, `--write REPORT.md` writes it and `--json`
prints `tribrach.evidence.v1`. Read then charge is refuted with the
shortest interleaving; the locked agreement (`billing.charge`) is checked.
-/

open Tribrach Tribrach.Evidence

namespace Subscription

def report : Report where
  title := "Verification report: parking subscription"
  sections := [
    { name := "Rules", claims := ofCards setup },
    { name := "Running at the same time", claims := ofRaces setup concurrency }]

end Subscription

def main (args : List String) : IO UInt32 := Subscription.report.main args
