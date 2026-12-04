#!/usr/bin/env sh
# Run by CI after `lake build`: the committed cards and report must match.
set -eu
lake exe cards --check RULES.md
lake exe report --check REPORT.md
# Adopting contract ids re-keys claims without losing them: against the
# report from before, the diff is `keyed` entries only, and nothing is
# removed or added.
tmp=$(mktemp)
lake exe report --json > "$tmp"
lake exe report diff evidence/before-contracts.json "$tmp" --json --fail-on removed,added,weaker,refuted > "$tmp.diff"
diff -u evidence/adopt-contracts.diff.json "$tmp.diff"
rm -f "$tmp" "$tmp.diff"
