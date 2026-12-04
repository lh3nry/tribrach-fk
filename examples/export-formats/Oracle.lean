import CounterExport

/-- `lake exe oracle --seed N [--count K] [--length L] | --exhaustive [--out PATH]`:
vectors for the counter, computed by the model. -/
def main (args : List String) : IO UInt32 :=
  Tribrach.Oracle.main CounterExport.codec CounterExport.domain args
