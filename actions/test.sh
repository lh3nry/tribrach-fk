#!/bin/sh
# Runs the actions' scripts on fixtures (CI calls it after building
# examples/feedback-triage). Positive and expected-fail cases:
#  - an issue with a duplicate-id report triages as a bug, with its labels;
#  - an issue whose report isn't JSON triages as need-info (malformed);
#  - an issue with no report is skipped;
#  - a diff where a claim got weaker annotates an error, a revision a notice.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
fixture="$root/examples/feedback-sources/fixtures/issue-event.json"
triage() { (cd "$root/examples/feedback-triage" && lake exe triage --json "$1/reports.json") > "$1/triage.jsonl"; }
expect() { if [ "$1" = "$2" ]; then echo "ok   $3"; else echo "FAIL $3: got '$1', want '$2'"; exit 1; fi; }

python3 "$root/actions/issue-triage/issue.py" pull "$fixture" "$tmp/bug" > /dev/null
triage "$tmp/bug"
python3 "$root/actions/issue-triage/issue.py" digest "$tmp/bug" > /dev/null
expect "$(cat "$tmp/bug/outcome")" bug "a duplicate-id report is a bug"
expect "$(head -1 "$tmp/bug/labels")" triage:bug "its first label"
has() { if grep -q "$1" "$2"; then echo "ok   $3"; else echo "FAIL $3"; exit 1; fi; }
has 'Replay (test case)' "$tmp/bug/digest.md" "its digest carries the replay"

python3 - "$fixture" "$tmp" <<'PY'
import json, sys
e = json.load(open(sys.argv[1]))
e["issue"]["body"] = "### What happened?\n\nbroken\n\n```tribrach-report\n{not json\n```\n"
json.dump(e, open(sys.argv[2] + "/bad.json", "w"))
e["issue"]["body"] = "No report here."
json.dump(e, open(sys.argv[2] + "/none.json", "w"))
PY
python3 "$root/actions/issue-triage/issue.py" pull "$tmp/bad.json" "$tmp/bad" --model todo.v1 > /dev/null
triage "$tmp/bad"
python3 "$root/actions/issue-triage/issue.py" digest "$tmp/bad" > /dev/null
expect "$(cat "$tmp/bad/outcome")" need-info "a report that isn't JSON needs info"
has "isn't valid JSON (line 1" "$tmp/bad/digest.md" "its digest says where the JSON breaks"
python3 "$root/actions/issue-triage/issue.py" pull "$tmp/none.json" "$tmp/none" > /dev/null
expect "$(cat "$tmp/none/reports.json")" "[]" "an issue with no report is skipped"

cat > "$tmp/diff.json" <<'JSON'
{"format": "tribrach.evidence-diff.v1", "entries": [
  {"key": "Races/booking", "changes": ["weaker"], "head": {"level": "tested", "statement": "no double booking"}},
  {"key": "Rules/refund", "changes": ["revised"], "head": {"level": "proved", "statement": "refund window"}},
  {"key": "Rules/same", "changes": []}]}
JSON
out=$(python3 "$root/actions/pr-check/annotate.py" "$tmp/diff.json" weaker,refuted)
expect "$(echo "$out" | grep -c '^::error')" 1 "a weaker claim annotates an error"
expect "$(echo "$out" | grep -c '^::notice')" 1 "a revised claim annotates a notice"
rm -rf "$tmp"
