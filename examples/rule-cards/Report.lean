import Seats
import Tribrach.Evidence

/-!
# The booking rules' evidence, per spec requirement

`lake exe report` reads `SPEC.md` (or the spec named by `TRIBRACH_SPEC`)
and gives a claim per rule and a claim per requirement. A requirement
edited without reading its rule again drops to `unknown`, so the pull
request check (`actions/pr-check`) reports it as weaker evidence.
-/

open Tribrach Tribrach.Evidence

def report (md : String) : Report where
  title := "Evidence: two-seat booking"
  sections := [
    { name := "Rules", claims := ofCards Seats.setup },
    { name := "Spec", claims := ofSpec Seats.setup md }]

def main (args : List String) : IO UInt32 := do
  let path := (← IO.getEnv "TRIBRACH_SPEC").getD "SPEC.md"
  (report (← IO.FS.readFile path)).main args
