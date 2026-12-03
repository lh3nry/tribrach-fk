import ParkingStore.MigrationExport
import ParkingStore.Minutes

open Parking.Store.Minutes in
def main (args : List String) : IO UInt32 := do
  let r ← MigrationExport.runAll args
  if r != 0 then return r
  if args == ["--check"] then
    if (← IO.FS.readFile fillsPath) != fillsText then
      IO.eprintln s!"{fillsPath} is out of date; run `lake exe export`"
      return 1
    IO.println s!"{fillsPath} is up to date"
    return 0
  IO.FS.writeFile fillsPath fillsText
  IO.println s!"wrote {fillsPath}"
  return 0
