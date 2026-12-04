#!/usr/bin/env sh
# Run by CI after `lake build`: the committed pages must match, and each
# design's race result must be the one it expects (cards exits 1 otherwise).
set -eu
lake exe cards --check RULES.md
lake exe report --check REPORT.md
lake exe repro --check REPRO.md
lake exe triage reports.json
