# Verification report: persisted parking sessions

Overall: **unknown** (the weakest claim decides). 8 proved, 3 checked, 6 unknown.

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

## Version 2 migration (Lean)

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | The expand migration keeps every version 1 invariant and queues nothing. | theorem `Parking.Store.expand_inv` |
| PROVED | A rollback to version 1 keeps every version 1 invariant. | theorem `Parking.Store.shrink_inv` |
| PROVED | A rollback loses something exactly when a session had an EV answer or a car was queued. | theorem `Parking.Store.expand_shrink_iff` |

## Version 2 migration (cases)

| Evidence | Claim | Source |
| --- | --- | --- |
| CHECKED | Each migration case stores or is refused as MIGRATION.md says: v2 writers only after expand, v1 writers refused after contract, contract refused while an old session has no answer. | lake exe export (9 cases over 3 phases) |

## In a database

| Evidence | Claim | Source |
| --- | --- | --- |
| UNKNOWN | A real database reaches the same rows, or refuses the same step for the same reason, on every case. | replay exported/parking.tables.json with a store adapter (tribrach-data) |
| UNKNOWN | A real database migrates the same way, or refuses the same step for the same reason, on every migration case. | replay exported/parking-migrate.tables.json with a store adapter (tribrach-data) |
| UNKNOWN | Stored sessions' authorizations match their amount and currency, which spans two rows and no constraint holds. | a query over the stored rows after the model cases (tribrach-data) |
| UNKNOWN | Stored sessions' expiry and charge follow from the zone and length, which spans columns and no constraint holds. | a query over the stored rows after the model cases (tribrach-data) |

## In host code

| Evidence | Claim | Source |
| --- | --- | --- |
| UNKNOWN | The Go store layer gives the same reply and keeps the same sessions and authorizations after every request. | replay exported/parking.vectors.json with tribrach-go |
| UNKNOWN | The Go function linked to Parking.Store.persist was checked against the model's current stamp. | go vet with tribrach-go over exported/parking.manifest.json |

Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).
