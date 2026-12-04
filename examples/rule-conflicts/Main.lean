import Refunds

/-- `lake exe conflicts written|fixed [--write PATH | --check PATH] [--expect-conflict]`. -/
def main : List String → IO UInt32
  | "written" :: rest => Refunds.asWritten.conflictMain "Rule conflicts: refunds as written" rest
  | "fixed" :: rest => Refunds.fixed.conflictMain "Rule conflicts: refunds, fixed" rest
  | _ => do IO.eprintln "usage: conflicts written|fixed [--write PATH | --check PATH] [--expect-conflict]"; return 2
