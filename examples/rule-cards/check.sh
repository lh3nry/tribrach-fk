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
