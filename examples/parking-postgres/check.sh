#!/usr/bin/env sh
# Run by CI after `lake build`: the exported tables and the report must match.
set -eu
lake exe export --check
lake exe report --check REPORT.md
