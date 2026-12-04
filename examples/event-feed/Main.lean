import Feed

/-- `lake exe cards [--write PATH | --check PATH | --json]`. -/
def main (args : List String) : IO UInt32 := Feed.setup.mainWith Feed.concurrency args
