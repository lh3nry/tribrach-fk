import ParkingStore
import Tribrach.Evidence

/-!
# The persisted parking sessions report

`lake exe report` prints it, `--write REPORT.md` writes it and `--json`
prints `tribrach.evidence.v1`. Proofs are about the model; the table checks
are about the exported cases; what a real database does is only known once
a store adapter replays them, so those claims stay `unknown` here.
-/

open Tribrach Tribrach.Evidence Tribrach.Table Parking.Store

def report : Report where
  title := "Verification report: persisted parking sessions"
  sections := [
    { name := "Model (Lean)"
      claims := [
        Claim.ofProof "Parking.Store.persist_preserves" "After any request, every stored session has an authorization for its amount and currency, a known zone, a valid length, the zone's charge for it, and unique ids." "Parking.Store.persist_preserves" persist_preserves,
        Claim.ofProof "Parking.Store.persist_rejected_keeps" "A request that isn't started stores nothing." "Parking.Store.persist_rejected_keeps" persist_rejected_keeps,
        Claim.ofProof "Parking.Store.persist_started_stored" "A started answer means the session is stored with the answer's charge and expiry." "Parking.Store.persist_started_stored" persist_started_stored,
        Claim.ofProof "Parking.Store.runAll_inv" "Any sequence of valid requests from an empty store keeps every invariant." "Parking.Store.runAll_inv" runAll_inv,
        Claim.ofProof "Parking.Host.vectors_keep_invariants" "Every state in the host replay vectors keeps every invariant, so a store layer that matches them never holds a state the model rejects." "Parking.Host.vectors_keep_invariants" Parking.Host.vectors_keep_invariants] },
    { name := "Tables and cases"
      claims := [
        { subject := "model rows", statement := "On every model case, the reference store ends with exactly the model's rows."
          level := if Export.problems.isEmpty then .checked else .refuted, source := "lake exe export"
          scope := some s!"{Export.modelCases.length} model cases" },
        { subject := "row checks", statement := "Every inserted row's table checks agree with its wire type's Ty.check."
          level := if Export.problems.isEmpty then .checked else .refuted, source := "lake exe export"
          scope := some s!"{(Export.cases.flatMap Export.inserted).length} rows in {Export.cases.length} cases" }] },
    { name := "Version 2 migration (Lean)"
      claims := [
        Claim.ofProof "Parking.Store.expand_inv" "The expand migration keeps every version 1 invariant and queues nothing." "Parking.Store.expand_inv" @expand_inv,
        Claim.ofProof "Parking.Store.shrink_inv" "A rollback to version 1 keeps every version 1 invariant." "Parking.Store.shrink_inv" @shrink_inv,
        Claim.ofProof "Parking.Store.expand_shrink_iff" "A rollback loses something exactly when a session had an EV answer or a car was queued." "Parking.Store.expand_shrink_iff" expand_shrink_iff] },
    { name := "Version 2 migration (cases)"
      claims := [
        { subject := "migration cases", statement := "Each migration case stores or is refused as MIGRATION.md says: v2 writers only after expand, v1 writers refused after contract, contract refused while an old session has no answer."
          level := if MigrationExport.problems.isEmpty then .checked else .refuted, source := "lake exe export"
          scope := some s!"{MigrationExport.cases.length} cases over {MigrationExport.phases.length} phases" }] },
    { name := "In a database"
      claims := [
        { subject := "replay", statement := "A real database reaches the same rows, or refuses the same step for the same reason, on every case."
          level := .unknown, source := "replay exported/parking.tables.json with a store adapter (tribrach-data)" },
        { subject := "migration replay", statement := "A real database migrates the same way, or refuses the same step for the same reason, on every migration case."
          level := .unknown, source := "replay exported/parking-migrate.tables.json with a store adapter (tribrach-data)" },
        { subject := "paid", statement := "Stored sessions' authorizations match their amount and currency, which spans two rows and no constraint holds."
          level := .unknown, source := "a query over the stored rows after the model cases (tribrach-data)" },
        { subject := "priced", statement := "Stored sessions' expiry and charge follow from the zone and length, which spans columns and no constraint holds."
          level := .unknown, source := "a query over the stored rows after the model cases (tribrach-data)" }] },
    { name := "In host code"
      claims := [
        { subject := "host replay", statement := "The Go store layer gives the same reply and keeps the same sessions and authorizations after every request."
          level := .unknown, source := "replay exported/parking.vectors.json with tribrach-go" },
        { subject := "host link", statement := "The Go function linked to Parking.Store.persist was checked against the model's current stamp."
          level := .unknown, source := "go vet with tribrach-go over exported/parking.manifest.json" }] }]

def main (args : List String) : IO UInt32 := report.main args
