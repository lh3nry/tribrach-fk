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

def designName (d : Parking.Backfill.Design) : String :=
  match d.guarded, d.dualWrite with
  | false, false => "naive (no version guard, version 1 writers still running)"
  | true, false => "version guard only (version 1 writers still running)"
  | false, true => "dual writes only (no version guard)"
  | true, true => "guarded (dual writes and a version guard)"

def searchDepth : Nat := 7

def backfillSearch : List Claim :=
  [Parking.Backfill.naive, ⟨true, false⟩, ⟨false, true⟩, Parking.Backfill.guarded].map fun d =>
    let (found, n) := Parking.Backfill.search d searchDepth
    match found with
    | some trace =>
      { subject := s!"backfill search: {designName d}"
        statement := s!"Bounded search finds a violation in the {designName d} design: " ++
          ", ".intercalate (trace.map Parking.Backfill.Op.render)
        level := .checked, source := "Parking.Backfill.search", scope := some s!"{n} sequences of up to {searchDepth} ops, chunks of 1" }
    | none =>
      { subject := s!"backfill search: {designName d}"
        statement := s!"Bounded search finds no violation in the {designName d} design."
        level := .checked, source := "Parking.Backfill.search", scope := some s!"{n} sequences of up to {searchDepth} ops, chunks of 1" }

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
    { name := "Backfill under concurrent writes: bounded search"
      claims := backfillSearch },
    { name := "Backfill under concurrent writes: safety (Lean)"
      claims := [
        Claim.ofProof "Parking.Backfill.step_preserves" "With dual writes and a version-guarded UPDATE, every application write, backfill step, crash and retried chunk keeps each row's new column empty or exactly f(old), and filled below the marker. Proved for any per-row transformation f." "Parking.Backfill.step_preserves" @Parking.Backfill.step_preserves,
        Claim.ofProof "Parking.Backfill.model_preserves" "As a relational model, every allowed trace keeps that invariant (Tribrach.trace_preserves)." "Parking.Backfill.model_preserves" @Parking.Backfill.model_preserves,
        Claim.ofProof "Parking.Backfill.complete_of_marker" "Once the marker passes every id, the table is validated: every row's new column is f(old)." "Parking.Backfill.complete_of_marker" @Parking.Backfill.complete_of_marker,
        Claim.ofProof "Parking.Backfill.naive_lost_update" "In the naive design, an extension between a chunk's read and its write is overwritten with the old length." "Parking.Backfill.naive_lost_update" Parking.Backfill.naive_lost_update,
        Claim.ofProof "Parking.Backfill.naive_marker_lies" "In the naive design, the marker can pass every id it saw while a later row has no value." "Parking.Backfill.naive_marker_lies" Parking.Backfill.naive_marker_lies] },
    { name := "Backfill under concurrent writes: progress"
      claims := [
        Claim.ofProof "Parking.Backfill.finish" "If the worker runs whole chunks often enough, the marker passes every id within as many chunks as there are rows left, and the table is validated." "Parking.Backfill.finish" @Parking.Backfill.finish,
        { subject := "backfill fairness", statement := "The worker eventually runs whole chunks, and the application doesn't keep inserting faster than it backfills. Nothing here says when."
          level := .assumed, source := "assumption of Parking.Backfill.finish" },
        { subject := "backfill store facts", statement := "Ids only grow, each step is one transaction, every application write bumps the row's version, and the validation query runs before the column is made required."
          level := .assumed, source := "assumptions of Parking.Backfill; the PostgreSQL fixture (tribrach-data) tests the conflicting writes" }] },
    { name := "In a database"
      claims := [
        { subject := "backfill fixture", statement := "On PostgreSQL, a chunk's UPDATE racing an application write loses the write without a version guard and keeps it with one, and an interrupted backfill resumes from its marker."
          level := .unknown, source := "the backfill fixture in tribrach-data" },
        { subject := "replay", statement := "A real database reaches the same rows, or refuses the same step for the same reason, on every case."
          level := .unknown, source := "replay exported/parking.tables.json with a store adapter (tribrach-data)" },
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
