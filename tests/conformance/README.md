# Instrument conformance

Every instrument runs these cases for each format version it declares in its
`tribrach-package.toml`, and must produce exactly the expected results.
`python tools/conformance.py` is the reference implementation and runs in
core CI, so the cases stay consistent with each other. `patterns.json` trees
and all of `wire.json` and `tables.json` are written by Lean (`Pat.tree`,
`tools/WireCases.lean`, `tools/TableCases.lean`, `tools/StoreFacetsCases.lean`), and CI fails if the committed files differ.

| File | Checks |
| --- | --- |
| `annotations.json` | Reading one comment line: directive, argument or error (`missing-argument`, `extra-argument`, `bad-stamp`, `unknown-directive`); lines that aren't directives give `null` |
| `drift.json` | Comparing host links with the manifest for one owner: `ok`, `drift`, `unstamped`, `unknown`, `symbol-mismatch`, `missing` |
| `replay.json` | Replaying vectors: JSON equality rules, stopping at the first differing step, and what the report names |
| `patterns.json` | String patterns a schema may use: the pattern tree (the source of truth), the regex rendered from it, and strings it must accept and reject. Regexes follow ECMA-262, so `$` matches only at the very end |
| `wire.json` | Wire primitives: a JSON Schema as core exports it, an input as JSON text, and the JSON a codec writes back after reading it, or `error`. Covers whole numbers written `2.0` or `1e2`, string lengths in code points, decimal strings, instants at any offset written back in UTC, closed objects, absent versus `null`, tagged unions, duplicate keys and malformed text |
| `tables.json` | Store adapters: neutral table descriptions (columns, named checks, keys, foreign keys with delete rules) and cases of inserts and deletes, each with the rows that result or the step refused and why (`check` with the check's id, `primary-key`, `unique`, `foreign-key`, `restrict`, `unknown-column`). A check the store can't enforce (by the adapter's declared `capabilities`) is enforced by the app's decoders, with the same outcome |
| `evidence.json` | Reports: how evidence combines (`best`: a refutation wins, else the strongest piece; `all`: the weakest) and `tribrach.evidence.v1` reports with their overall level, each claim's key (`contract:<id>`, else `<section>/<subject>`) and keys used twice (`TR0601` in core). Reports validate against `schema/evidence.schema.json`. `diffs`: base and head reports with their `tribrach.evidence-diff.v1` (`schema/evidence-diff.schema.json`). `owners`: a `tribrach.owners.v1` file (last matching rule wins) with lookups, and `ownedDiff`, a diff naming owners and approvals |
| `store-facets.json` | Store facets and linter imports: a neutral `tribrach.store-facets.v1` file (facets, a keyword catalog with server ranges, two made-up linters' report shapes and rule mappings), its `TR0811`/`TR0812` issues, statements with the catalog rules they match, and linter reports with the findings an importer reads, the `tribrach.evidence.v1` report it writes (a claim per facet the linter covers and file: refuted with a trace per finding, else tested) and the findings it can't map, or why the report can't be read. Facets files validate against `schema/store-facets.schema.json` |

Outcome names are shared; diagnostic codes are each instrument's own
(`TRG…` for Go, `TRS…` for Swift). Whatever the code, each diagnostic
should name:

- the Lean definition;
- the reason, in the model's terms (for example "the model has no clock");
- the command that fixes it.

Drift is fixed deliberately: update the model or the host, run the vectors,
then re-stamp with the instrument's stamp command. A stamp is never edited
to silence an error.

Speed: link, purity and drift checks run on every build and should take
well under a second for a typical package. Replay runs with the tests.
