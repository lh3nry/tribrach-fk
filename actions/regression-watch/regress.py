"""What regression-watch should do with the repository's issues.

    python3 regress.py plan DIFF HEAD OPEN [--fail-on weaker,refuted] [--baseline NAME]
                            [--reports REPORTS --triage TRIAGE] [--run URL]
    python3 regress.py apply PLAN REPO LABEL      # needs GH_TOKEN; uses gh api

`plan` reads the evidence diff against the baseline (tribrach.evidence-diff.v1),
the current report (tribrach.evidence.v1), the issues already open with the
label (a JSON array of {number, body}), and optionally the closed bug reports
with their expected verdicts and how triage reads them now. It prints a JSON
plan: issues to open, to update and to close. Each issue is found again by a
hidden marker holding its key, so one claim keeps one issue.
"""
import json
import subprocess
import sys

MARK = "<!-- tribrach-regression:{} -->"


def claims(report):
    """Claims by key, the way core's Claim.key matches them."""
    out = {}
    for sec in report.get("sections", []):
        for c in sec.get("claims", []):
            key = f"contract:{c['contract']}" if c.get("contract") else f"{sec.get('name')}/{c.get('subject')}"
            out[key] = c
    return out


def marker_key(body):
    start = (body or "").find("<!-- tribrach-regression:")
    if start < 0:
        return None
    return body[start + len("<!-- tribrach-regression:"):body.find(" -->", start)]


def sentence(text):
    text = text.strip()
    return text if text.endswith((".", "!", "?")) else text + "."


def claim_issue(key, entry, claim, run, baseline=""):
    base = (entry.get("base") or {}).get("level", "absent")
    head = (entry.get("head") or {}).get("level", "absent")
    name = (claim.get("headline") or claim.get("subject") or claim.get("statement") or key).rstrip(". ")
    since = f" in `{baseline}`" if baseline else " at the baseline"
    lines = [MARK.format(key), f"**{name}** was {base}{since} and is {head} now.", "",
             f"**Claim:** {claim.get('statement', key)}"]
    if claim.get("source"):
        lines.append(f"**Evidence:** {claim['source']}" + (f" ({claim['scope']})" if claim.get("scope") else ""))
    if claim.get("trace"):
        lines += ["", "**Shortest failing case:**", ""] + [f"{i}. {s}" for i, s in enumerate(claim["trace"], 1)]
    if claim.get("fix"):
        lines += ["", f"**Fix:** {claim['fix']}"]
    if entry.get("owners"):
        lines += ["", "Owners: " + ", ".join(entry["owners"])]
    lines += ["", "This issue is updated on each run and closed when the claim is back to its baseline level."]
    if run:
        lines.append(f"Last run: {run}")
    return {"key": key, "title": f"Regression: {name} is {head}" + (f" since {baseline}" if baseline else ""), "body": "\n".join(lines) + "\n"}


def report_issue(rep, res, run, baseline=""):
    key = f"report:{rep['id']}"
    lines = [MARK.format(key),
             f"**A fixed bug is back.** Report `{rep['id']}` was closed as `{rep['triage']}`, "
             f"and triage now reads it as `{res['verdict']}`. Triage says: {sentence(res['reason'])}", ""]
    if rep.get("note"):
        lines += [f"> {rep['note']}", ""]
    replay = {k: rep[k] for k in ("start", "ops", "observed") if k in rep}
    lines += ["<details><summary>Replay</summary>", "", "```json", json.dumps(replay, indent=2), "```",
              "", "</details>", "",
              "This issue is closed when the report gets its verdict again."]
    if run:
        lines.append(f"Last run: {run}")
    return {"key": key, "title": f"Regression: fixed bug {rep['id']} is back", "body": "\n".join(lines) + "\n"}


def plan(diff, head, open_issues, fail_on, reports=None, triage=None, run="", baseline=""):
    now = claims(head)
    wanted = []
    for e in diff.get("entries", []):
        if set(e.get("changes", [])) & fail_on:
            wanted.append(claim_issue(e["key"], e, now.get(e["key"], {}), run, baseline))
    if reports is not None and triage is not None:
        verdicts = {r["report"]: r for r in triage}
        for rep in reports:
            res = verdicts.get(rep["id"])
            if rep.get("triage") and res and res["verdict"] != rep["triage"]:
                wanted.append(report_issue(rep, res, run))
    by_key = {marker_key(i.get("body")): i["number"] for i in open_issues if marker_key(i.get("body"))}
    keys = {w["key"] for w in wanted}
    return {
        "open": [w for w in wanted if w["key"] not in by_key],
        "update": [dict(w, number=by_key[w["key"]]) for w in wanted if w["key"] in by_key],
        "close": [{"key": k, "number": n} for k, n in sorted(by_key.items(), key=lambda kv: kv[1]) if k not in keys],
    }


def gh(*args):
    subprocess.run(["gh", "api", *args], check=True, stdout=subprocess.DEVNULL)


def apply(p, repo, label):
    for w in p["open"]:
        gh(f"repos/{repo}/issues", "-f", f"title={w['title']}", "-f", f"body={w['body']}", "-f", f"labels[]={label}")
        print(f"opened: {w['title']}")
    for w in p["update"]:
        gh("-X", "PATCH", f"repos/{repo}/issues/{w['number']}", "-f", f"title={w['title']}", "-f", f"body={w['body']}")
        print(f"updated #{w['number']}: {w['title']}")
    for c in p["close"]:
        gh(f"repos/{repo}/issues/{c['number']}/comments", "-f",
           "body=Back to its baseline level on this run, so closing. It reopens as a new issue if it regresses again.")
        gh("-X", "PATCH", f"repos/{repo}/issues/{c['number']}", "-f", "state=closed", "-f", "state_reason=completed")
        print(f"closed #{c['number']} ({c['key']})")


if __name__ == "__main__":
    def arg(name, default=None):
        return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default
    load = lambda p: json.load(open(p))
    if len(sys.argv) >= 5 and sys.argv[1] == "plan":
        triage = arg("--triage")
        print(json.dumps(plan(load(sys.argv[2]), load(sys.argv[3]), load(sys.argv[4]),
                              {c.strip() for c in arg("--fail-on", "weaker,refuted").split(",") if c.strip()},
                              load(arg("--reports")) if arg("--reports") else None,
                              [json.loads(l) for l in open(triage) if l.startswith("{")] if triage else None,
                              arg("--run", ""), arg("--baseline", "")), indent=2))
    elif len(sys.argv) == 5 and sys.argv[1] == "apply":
        apply(load(sys.argv[2]), sys.argv[3], sys.argv[4])
    else:
        sys.exit(__doc__)
