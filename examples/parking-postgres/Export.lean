import ParkingStore.MigrationExport
import ParkingStore.Minutes
import ParkingStore.Findings

/-- Write `text` to `path`, or with `--check` fail if it differs. -/
def writeOrCheck (args : List String) (path : System.FilePath) (text : String) : IO Bool := do
  if args == ["--check"] then
    if (← IO.FS.readFile path) != text then
      IO.eprintln s!"{path} is out of date; run `lake exe export`"
      return false
    IO.println s!"{path} is up to date"
    return true
  IO.FS.writeFile path text
  IO.println s!"wrote {path}"
  return true

def main (args : List String) : IO UInt32 := do
  let r ← MigrationExport.runAll args
  if r != 0 then return r
  let a ← writeOrCheck args Parking.Store.Minutes.fillsPath Parking.Store.Minutes.fillsText
  let b ← writeOrCheck args Parking.Store.Findings.findingsPath Parking.Store.Findings.findingsText
  return if a && b then 0 else 1
