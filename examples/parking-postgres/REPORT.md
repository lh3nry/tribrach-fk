# Verification report: persisted parking sessions

Overall: **unknown** (the weakest claim decides). 11 proved, 6 checked, 2 assumed, 6 unknown.

## Model (Lean)

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | After any request, every stored session has an authorization for its amount and currency, a known zone, a valid length, the zone's charge for it, and unique ids. | theorem `Parking.Store.persist_preserves` |
| PROVED | A request that isn't started stores nothing. | theorem `Parking.Store.persist_rejected_keeps` |
| PROVED | A started answer means the session is stored with the answer's charge and expiry. | theorem `Parking.Store.persist_started_stored` |
| PROVED | Any sequence of valid requests from an empty store keeps every invariant. | theorem `Parking.Store.runAll_inv` |
| PROVED | Every state in the host replay vectors keeps every invariant, so a store layer that matches them never holds a state the model rejects. | theorem `Parking.Host.vectors_keep_invariants` |

## Tables and cases

| Evidence | Claim | Source |
| --- | --- | --- |
| CHECKED | On every model case, the reference store ends with exactly the model's rows. | lake exe export (6 model cases) |
| CHECKED | Every inserted row's table checks agree with its wire type's Ty.check. | lake exe export (39 rows in 19 cases) |

## Backfill under concurrent writes: bounded search

| Evidence | Claim | Source |
| --- | --- | --- |
| CHECKED | Bounded search finds a violation in the naive (no version guard, version 1 writers still running) design: insert(3600), read, extend(0, 7200), write | Parking.Backfill.search (198 sequences of up to 7 ops, chunks of 1) |
| CHECKED | Bounded search finds a violation in the version guard only (version 1 writers still running) design: insert(3600), read, write, extend(0, 7200) | Parking.Backfill.search (202 sequences of up to 7 ops, chunks of 1) |
| CHECKED | Bounded search finds a violation in the dual writes only (no version guard) design: insert(3600), read, extend(0, 7200), write | Parking.Backfill.search (198 sequences of up to 7 ops, chunks of 1) |
| CHECKED | Bounded search finds no violation in the guarded (dual writes and a version guard) design. | Parking.Backfill.search (65189 sequences of up to 7 ops, chunks of 1) |

## Backfill under concurrent writes: safety (Lean)

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | With dual writes and a version-guarded UPDATE, every application write, backfill step, crash and retried chunk keeps each row's new column empty or exactly f(old), and filled below the marker. Proved for any per-row transformation f. | theorem `Parking.Backfill.step_preserves` |
| PROVED | As a relational model, every allowed trace keeps that invariant (Tribrach.trace_preserves). | theorem `Parking.Backfill.model_preserves` |
| PROVED | Once the marker passes every id, the table is validated: every row's new column is f(old). | theorem `Parking.Backfill.complete_of_marker` |
| PROVED | In the naive design, an extension between a chunk's read and its write is overwritten with the old length. | theorem `Parking.Backfill.naive_lost_update` |
| PROVED | In the naive design, the marker can pass every id it saw while a later row has no value. | theorem `Parking.Backfill.naive_marker_lies` |

## Backfill under concurrent writes: progress

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | If the worker runs whole chunks often enough, the marker passes every id within as many chunks as there are rows left, and the table is validated. | theorem `Parking.Backfill.finish` |
| ASSUMED | The worker eventually runs whole chunks, and the application doesn't keep inserting faster than it backfills. Nothing here says when. | assumption of Parking.Backfill.finish |
| ASSUMED | Ids only grow, each step is one transaction, every application write bumps the row's version, and the validation query runs before the column is made required. | assumptions of Parking.Backfill; the PostgreSQL fixture (tribrach-data) tests the conflicting writes |

## In a database

| Evidence | Claim | Source |
| --- | --- | --- |
| UNKNOWN | On PostgreSQL, a chunk's UPDATE racing an application write loses the write without a version guard and keeps it with one, and an interrupted backfill resumes from its marker. | the backfill fixture in tribrach-data |
| UNKNOWN | A real database reaches the same rows, or refuses the same step for the same reason, on every case. | replay exported/parking.tables.json with a store adapter (tribrach-data) |
| UNKNOWN | Stored sessions' authorizations match their amount and currency, which spans two rows and no constraint holds. | a query over the stored rows after the model cases (tribrach-data) |
| UNKNOWN | Stored sessions' expiry and charge follow from the zone and length, which spans columns and no constraint holds. | a query over the stored rows after the model cases (tribrach-data) |

## In host code

| Evidence | Claim | Source |
| --- | --- | --- |
| UNKNOWN | The Go store layer gives the same reply and keeps the same sessions and authorizations after every request. | replay exported/parking.vectors.json with tribrach-go |
| UNKNOWN | The Go function linked to Parking.Store.persist was checked against the model's current stamp. | go vet with tribrach-go over exported/parking.manifest.json |

Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).
