#!/usr/bin/env sh
# Run by CI after `lake build`: the committed pages must match, and each
# design's race result must be the one it expects (cards exits 1 otherwise).
set -eu
lake exe cards --check RULES.md
lake exe report --check REPORT.md
lake exe repro --check REPRO.md
# The PR check on a pull request that adds the sequence design must fail,
# and its comment must be the committed one.
tmp=$(mktemp -d)
lake exe report --base-json > "$tmp/base.json"
lake exe report --json > "$tmp/head.json"
if lake exe report diff "$tmp/base.json" "$tmp/head.json" --comment --fail-on weaker,refuted > "$tmp/comment.md"; then
  echo "the PR check must fail on the sequence design"; exit 1
fi
diff -u pr/comment.md "$tmp/comment.md"
rm -rf "$tmp"
