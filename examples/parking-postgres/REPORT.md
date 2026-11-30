# Verification report: persisted parking sessions

Overall: **unknown** (the weakest claim decides). 16 proved, 4 checked, 3 assumed, 7 unknown.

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

## Crash recovery: the naive design (Lean)

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | Without an idempotency key, a crash after storing and the client's retry give two authorizations and two sessions for one request. | theorem `Parking.Recovery.naive_retry_charges_twice` |
| PROVED | Without a request record, a crash after paying leaves an authorization that nothing stored points to. | theorem `Parking.Recovery.naive_orphan_invisible` |

## Crash recovery: safety of the keyed design (Lean)

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | Every step, crash, retry and reconciliation keeps it: stored sessions have payments' authorization for their request, a success means a stored session, and every authorization's request has a record. | theorem `Parking.Recovery.Keyed.step_preserves` |
| PROVED | As a relational model, every allowed trace keeps the invariant (Tribrach.trace_preserves). | theorem `Parking.Recovery.Keyed.model_preserves` |
| PROVED | No authorization backs two requests' sessions. | theorem `Parking.Recovery.Keyed.one_auth_each` |
| PROVED | An authorization with no session belongs to a request whose record isn't done, which reconciliation works through. | theorem `Parking.Recovery.Keyed.orphan_visible` |
| PROVED | On the schedule that charges the naive design twice, the keyed design pays once, stores one session and answers the client. | theorem `Parking.Recovery.keyed_retry_once` |

## Crash recovery: progress of the keyed design

| Evidence | Claim | Source |
| --- | --- | --- |
| PROVED | Once no attempt is running, reconciling every request with a record leaves none pending and every authorization with its session. | theorem `Parking.Recovery.Keyed.drain` |
| ASSUMED | A reconciler eventually visits every request not done, and retries stop or succeed. Nothing here says when. | assumption of Parking.Recovery.Keyed.drain |

## Crash recovery: assumptions

| Evidence | Claim | Source |
| --- | --- | --- |
| ASSUMED | Payments answers the same idempotency key with the same authorization, and answers reconciliation's query. It is simulated deterministically (Keyed.pay). | assumption of the model; test against the payments sandbox |
| ASSUMED | The store keeps one session per request key and one per authorization, and a commit's writes land together. | the unique keys in exported/parking-recovery.tables.json; a database replay tests them |
| CHECKED | On every crash schedule, the reference store ends with exactly the keyed model's rows, and both faulty writes are refused. | lake exe export-recovery (9 schedules and 2 faulty writes) |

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
| UNKNOWN | A real database reaches the same rows on every crash schedule and refuses both faulty writes. | replay exported/parking-recovery.tables.json with a store adapter (tribrach-data) |
| UNKNOWN | A real database migrates the same way, or refuses the same step for the same reason, on every migration case. | replay exported/parking-migrate.tables.json with a store adapter (tribrach-data) |
| UNKNOWN | Stored sessions' authorizations match their amount and currency, which spans two rows and no constraint holds. | a query over the stored rows after the model cases (tribrach-data) |
| UNKNOWN | Stored sessions' expiry and charge follow from the zone and length, which spans columns and no constraint holds. | a query over the stored rows after the model cases (tribrach-data) |

## In host code

| Evidence | Claim | Source |
| --- | --- | --- |
| UNKNOWN | The Go store layer gives the same reply and keeps the same sessions and authorizations after every request. | replay exported/parking.vectors.json with tribrach-go |
| UNKNOWN | The Go function linked to Parking.Store.persist was checked against the model's current stamp. | go vet with tribrach-go over exported/parking.manifest.json |

Levels, weakest to strongest: refuted, unknown, assumed, observed, tested, checked (every case within a stated scope), proved (a Lean theorem).
