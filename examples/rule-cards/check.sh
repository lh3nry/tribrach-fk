#!/usr/bin/env sh
# Run by CI after `lake build`: the committed cards must match the model.
set -eu
lake exe cards --check RULES.md
# The review page must match the reviews file, and with one rule stale and
# one waiting on new wording, requiring every rule approved must fail.
lake exe cards --review rules.reviews.json --check REVIEW.md
if lake exe cards --review rules.reviews.json --require-approved > /dev/null; then
  echo "two rules aren't approved at their current stamp, so --require-approved must fail"; exit 1
fi
# Every requirement in SPEC.md is stated by a rule written from its current
# text (or declared not a rule), and the page matches. SPEC.edited.md
# changes FR-002 without touching its rule, so it must fail.
lake exe cards --spec SPEC.md --review rules.reviews.json --check SPEC-CHECK.md
lake exe cards --spec SPEC.md --require-current > /dev/null
if lake exe cards --spec SPEC.edited.md --require-current > /dev/null 2>&1; then
  echo "SPEC.edited.md changes FR-002 after its rule was written, so --require-current must fail"; exit 1
fi
# The evidence report has a claim per requirement: editing FR-002 without
# its rule makes that claim weaker, which fails a pull request check.
tmp=$(mktemp -d)
lake exe report --json > "$tmp/base.json"
TRIBRACH_SPEC=SPEC.edited.md lake exe report --json > "$tmp/head.json"
if lake exe report diff "$tmp/base.json" "$tmp/head.json" --comment --fail-on weaker > "$tmp/diff.md" 2>&1; then
  echo "editing FR-002 without its rule must weaken the FR-002 claim"; exit 1
fi
grep -q 'record `req "FR-002" "94617bc00134512e"`' "$tmp/diff.md" || { echo "the diff must say which stamp to record"; exit 1; }
