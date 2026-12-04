"""Reads the report attached to a GitHub issue, and writes the digest for it.

    python3 issue.py pull EVENT OUT [--model ID]   # -> OUT/reports.json
    lake exe triage --json OUT/reports.json > OUT/triage.jsonl
    python3 issue.py digest OUT [--rules-url URL]  # -> OUT/digest.md, labels, outcome, group

`pull` reads the issue from the Actions event file, finds the fenced
```tribrach-report block and wraps it in a tribrach.report.v1 envelope. Only
the report and where it came from are kept; nothing else in the issue is.
The body is untrusted: it is parsed as JSON and never run.
"""
import json
import pathlib
import re
import sys

MARKER = "<!-- tribrach-triage -->"
REPORT_KEYS = ("stamp", "privacy", "start", "ops", "observed", "expected")

NEXT = {
    "code-bug": "The app did something the model doesn't allow. The replay below is a ready-made test case.",
    "expectation-mismatch": "The app followed its rules here, so this is a question about what the rules should be.",
    "model-gap": "The report shows something the model doesn't cover yet, so it can't be judged until the model grows.",
    "malformed": "The attached report couldn't be read. This usually means the app's capture is broken.",
    "version-mismatch": "This report came from another model version, so replaying it here would prove nothing.",
    "cannot-reproduce": "The app, the model and the expectation all agree, so there is nothing to reproduce.",
}


def section(body, heading):
    m = re.search(rf"### {re.escape(heading)}\s*\n(.*?)(?:\n### |\Z)", body, re.S)
    return m.group(1).strip() if m else ""


def envelope(issue, model):
    """The issue's report as a tribrach.report.v1 envelope, or None, and
    why the report can't be read (or None)."""
    body = issue.get("body") or ""
    m = re.search(r"```tribrach-report\s*\n(.*?)\n```", body, re.S)
    if not m:
        return None, None
    env = {"format": "tribrach.report.v1", "id": f"github-issue-{issue['number']}",
           "source": {"service": "github-issue", "ref": str(issue["number"]), "url": issue["html_url"]}}
    try:
        payload = json.loads(m.group(1))
        why = None if isinstance(payload, dict) else "the attached report is JSON, but not an object"
    except json.JSONDecodeError as e:
        payload, why = None, f"the attached report isn't valid JSON (line {e.lineno}, column {e.colno}: {e.msg.lower()})"
    if why:
        # Triage says malformed: an envelope with no operations to replay.
        env["model"] = model or "unknown"
        return env, why
    env["model"] = payload.get("model") or model or "unknown"
    for key in REPORT_KEYS:
        if key in payload:
            env[key] = payload[key]
    version, _, platform = section(body, "App version").partition(" ")
    if version:
        env["app"] = {"version": version, "platform": platform.strip("()")}
    note = section(body, "What happened?")
    if note:
        env["note"] = note
    return env, None


def pull(event, out, model):
    issue = json.loads(pathlib.Path(event).read_text())["issue"]
    env, why = envelope(issue, model)
    out.mkdir(parents=True, exist_ok=True)
    (out / "unreadable").write_text(why or "")
    (out / "reports.json").write_text(json.dumps([env] if env else [], indent=2) + "\n")
    print("report found" if env else "no report attached")


def digest(out, rules_url):
    rep = json.loads((out / "reports.json").read_text())[0]
    res = next(json.loads(l) for l in (out / "triage.jsonl").read_text().splitlines() if l.startswith("{"))
    verdict = res["verdict"]
    unreadable = (out / "unreadable").read_text() if (out / "unreadable").exists() else ""
    # Say what was wrong with the text itself, not what triage made of the gap.
    evidence = [unreadable] if verdict == "malformed" and unreadable else res["evidence"]
    lines = [
        MARKER,
        f"**Tribrach triage: {res['outcome']}** ({res['confidence']['level']} confidence;"
        f" {verdict.replace('-', ' ')})",
        "",
        NEXT.get(verdict, ""),
        "",
        *[f"- {e}" for e in evidence],
        "",
        "Counted signals: " + (", ".join(f"{g['name'].replace('-', ' ')} {g['count']}"
                                        for g in res["confidence"]["signals"]) or "none"),
    ]
    if verdict == "expectation-mismatch" and rules_url:
        lines += ["", f"What the rules say, in plain words: {rules_url}"]
    if verdict == "code-bug":
        replay = {k: rep[k] for k in ("start", "ops", "observed") if k in rep}
        lines += ["", "<details><summary>Replay (test case)</summary>", "", "```json",
                  json.dumps(replay, indent=2), "```", "", "</details>"]
    lines += ["", f"<sub>Model {res['model']} · group `{res['group']}` · "
                  "updated on each edit of this issue</sub>"]
    (out / "digest.md").write_text("\n".join(lines) + "\n")
    labels = [f"triage:{res['outcome']}", f"triage:{verdict}", f"group:{res['group']}"]
    (out / "labels").write_text("\n".join(labels) + "\n")
    (out / "outcome").write_text(res["outcome"])
    (out / "group").write_text(res["group"])
    print(f"{res['outcome']} ({verdict})")


if __name__ == "__main__":
    def arg(name, default=""):
        return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "pull" and len(sys.argv) >= 4:
        pull(sys.argv[2], pathlib.Path(sys.argv[3]), arg("--model"))
    elif cmd == "digest" and len(sys.argv) >= 3:
        digest(pathlib.Path(sys.argv[2]), arg("--rules-url"))
    else:
        sys.exit(__doc__)
