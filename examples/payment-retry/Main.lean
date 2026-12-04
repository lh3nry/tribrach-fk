import Charge

/-- `lake exe cards [--write PATH | --check PATH | --json]`. -/
def main (args : List String) : IO UInt32 := Charge.setup.mainWith Charge.concurrency args
