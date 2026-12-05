#!/bin/sh
# The parents of the newest merge commit a pull request brings: on the
# head's first-parent history, not on the base. Prints one SHA per line,
# nothing when the pull request has no merge commit. A parent the base
# already has (the base merged into the branch to catch up) is not a side the
# pull request brings, so it is left out; with fewer than two sides left
# there is nothing to compare and nothing is printed.
#
#   sh merge-parents.sh BASE_SHA HEAD_SHA
#
# Start from the pull request's head SHA, not HEAD: on pull_request events
# the checkout is GitHub's synthetic merge of head into base, whose parents
# are the base tip and the head, not the branches the pull request merged.
set -eu
merge=$(git rev-list --merges --first-parent --max-count=1 "$1..$2")
[ -n "$merge" ] || exit 0
sides=""
for p in $(git rev-list --parents -n 1 "$merge" | cut -d' ' -f2-); do
  if ! git merge-base --is-ancestor "$p" "$1"; then sides="$sides $p"; fi
done
[ "$(echo $sides | wc -w)" -ge 2 ] || exit 0
echo $sides | tr ' ' '\n'
