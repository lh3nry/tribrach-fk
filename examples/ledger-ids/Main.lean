import Ledger

/-- `lake exe cards [--write PATH | --check PATH | --json]`. -/
def main (args : List String) : IO UInt32 := Ledger.setup.mainWith Ledger.concurrency args
