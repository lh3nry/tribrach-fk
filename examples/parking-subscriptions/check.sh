#!/usr/bin/env sh
# Run by CI after `lake build`, which compiled Billing (so its proofs hold
# and it rewrote exported/). The committed pages must match, each design's
# race result must be the one it expects (cards exits 1 otherwise), and the
# exported billing contract must agree with a JSON Schema validator.
set -eu
lake exe cards --check RULES.md
lake exe report --check REPORT.md
lake exe repro --check repros
python3 check_exported.py
