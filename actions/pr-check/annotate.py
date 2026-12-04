"""Annotations for the run, from a tribrach.evidence-diff.v1 file: an error
for each entry with a change named in fail-on, a notice for other changes.

    python3 annotate.py diff.json weaker,refuted
"""
import json
import sys


def esc(s):
    # Workflow command values: %, CR and LF must be escaped.
    return s.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def lines(diff, fail_on):
    out = []
    for e in diff.get("entries", []):
        changes = e.get("changes", [])
        if not changes:
            continue
        kind = "error" if set(changes) & fail_on else "notice"
        claim = e.get("head") or e.get("base") or {}
        text = f"{', '.join(changes)}: {claim.get('statement', '')}".rstrip(": ")
        out.append(f"::{kind} title=Tribrach {esc(e['key'])}::{esc(text)}")
    return out


if __name__ == "__main__":
    diff = json.load(open(sys.argv[1]))
    fail_on = {c.strip() for c in sys.argv[2].split(",") if c.strip()}
    for line in lines(diff, fail_on):
        print(line)
