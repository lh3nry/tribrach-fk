import Subscription

/-- `lake exe cards [--write PATH | --check PATH | --json]`. -/
def main (args : List String) : IO UInt32 := Subscription.setup.mainWith Subscription.concurrency args
