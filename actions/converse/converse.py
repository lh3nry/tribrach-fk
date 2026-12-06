"""Answer `/tribrach` commands left in pull request and issue comments.

    python3 converse.py pack pr DIFF HEAD            # hint + data block for the PR check's comment
    python3 converse.py pack issue TRIAGE [EVIDENCE] # hint + data block for the triage digest
    python3 converse.py answer EVENT COMMENTS [--bot LOGIN]

The PR check and issue triage end their comments with a hidden data block
(`<!-- tribrach-data:... -->`, gzip + base64 JSON) holding what they found.
`answer` reads the comment that triggered the workflow, finds the newest
data block in a comment written by the bot (`--bot`, default
github-actions[bot]; data blocks in anyone else's comment are ignored, so
they can't be forged), and writes the reply to stdout. Nothing is built or
run: answers come only from what the checks already proved or replayed.

Commands (the first one in a comment counts):
    /tribrach why [N]   why the check failed, or why triage reached its verdict
    /tribrach fix [N]   the change that makes the rule hold again
    /tribrach rules     every claim the check knows and how strongly it holds
    /tribrach help      this list

The comment text is untrusted: only the command name and a number are read
from it, and neither is echoed back except as one of the names above.
"""
import base64
import gzip
import json
import re
import sys

MARK = "<!-- tribrach-data:"
COMMANDS = ("why", "fix", "rules", "help")
LEVELS = ["refuted", "unchecked", "assumed", "tested", "checked", "proved"]


def key_of(sec, c):
    return f"contract:{c['contract']}" if c.get("contract") else f"{sec.get('name')}/{c.get('subject')}"


def name_of(c, key=""):
    return (c.get("headline") or c.get("subject") or c.get("statement") or key).rstrip(". ")


def slim(c):
    return {k: c[k] for k in ("headline", "subject", "statement", "source", "scope", "level", "trace", "fix") if k in c}


HINT = "<sub>Ask me in a comment: `/tribrach why` · `/tribrach fix` · `/tribrach rules` · `/tribrach help`</sub>"


def block(data):
    raw = base64.b64encode(gzip.compress(json.dumps(data, separators=(",", ":")).encode())).decode()
    return f"{MARK}{raw} -->"


def unblock(body):
    m = re.search(re.escape(MARK) + r"([A-Za-z0-9+/=]+) -->", body or "")
    if not m:
        return None
    try:
        return json.loads(gzip.decompress(base64.b64decode(m.group(1))))
    except (ValueError, OSError):
        return None


def pack_pr(diff, head):
    claims = {}
    for sec in head.get("sections", []):
        for c in sec.get("claims", []):
            claims[key_of(sec, c)] = slim(c)
    changed = [{"key": e["key"], "changes": e["changes"],
                "base": (e.get("base") or {}).get("level", "absent"),
                "head": (e.get("head") or {}).get("level", "absent"),
                "owners": e.get("owners", [])}
               for e in diff.get("entries", []) if e.get("changes") and e["changes"] != ["keyed"]]
    return {"kind": "pr", "changed": changed, "claims": claims}


def pack_issue(res, evidence):
    rules = []
    if evidence:
        names = [q for t in res.get("evidence", []) + ([res["atOnce"]["problem"]] if res.get("atOnce") else [])
                 for q in re.findall(r'"([^"]+)"', t)]
        for sec in evidence.get("sections", []):
            for c in sec.get("claims", []):
                text = " ".join(str(c.get(k, "")) for k in ("headline", "statement", "subject")).lower()
                if any(n.lower() in text for n in names):
                    rules.append(slim(c))
    # One line per rule: where variants share a name (the design that races
    # and the one that doesn't), keep the weakest, which is the one broken.
    rank = lambda r: LEVELS.index(r.get("level")) if r.get("level") in LEVELS else len(LEVELS)
    weakest = {}
    for r in rules:
        if name_of(r) not in weakest or rank(r) < rank(weakest[name_of(r)]):
            weakest[name_of(r)] = r
    rules = list(weakest.values())
    keep = ("verdict", "outcome", "confidence", "reason", "evidence", "atOnce", "model")
    return {"kind": "issue", "triage": {k: res[k] for k in keep if k in res}, "rules": rules}


def command(body):
    """The first `/tribrach <command> [N]` in the comment, or None."""
    for line in (body or "").splitlines():
        m = re.search(r"(?:^|\s)/tribrach(?:[ \t]+(\w+))?(?:[ \t]+(\d{1,3}))?\b", line, re.I)
        if m:
            name = (m.group(1) or "help").lower()
            return (name if name in COMMANDS else "unknown"), (int(m.group(2)) if m.group(2) else None)
    return None


HELP = ["You can ask me, one command per comment:", "",
        "- `/tribrach why [N]`: why the check failed (or why triage reached its verdict), with the shortest failing case",
        "- `/tribrach fix [N]`: the change that makes the rule hold again",
        "- `/tribrach rules`: every claim the check knows and how strongly it holds",
        "- `/tribrach help`: this list", "",
        "N picks one rule when several changed. My answers come from the check's own results, never from a guess."]


def failing(data):
    return [e for e in data["changed"] if set(e["changes"]) & {"weaker", "refuted", "removed"}] or data["changed"]


def pick(items, n):
    if n is None:
        return items, ""
    if 1 <= n <= len(items):
        return [items[n - 1]], ""
    return [], f"There is no rule {n} here; this check has {len(items)}."


def why_pr(data, n):
    items, err = pick(failing(data), n)
    if err:
        return [err]
    if not items:
        return ["Nothing changed for any rule on this pull request, so there is nothing to explain."]
    out = []
    for i, e in enumerate(items, 1):
        c = data["claims"].get(e["key"], {})
        num = f"{n or i}. " if len(failing(data)) > 1 else ""
        extra = [x for x in e["changes"] if x != e["head"]]
        out += [f"**{num}{name_of(c, e['key'])}** was {e['base']} on the base and is {e['head']} here"
                + (f" ({', '.join(extra)})." if extra else "."), ""]
        if c.get("statement"):
            out += [f"The claim: {c['statement']}", ""]
        if c.get("source"):
            out += [f"Evidence: {c['source']}" + (f" ({c['scope']})" if c.get("scope") else ""), ""]
        if c.get("trace"):
            out += ["", "The shortest way it breaks:", ""] + [f"{j}. {s}" for j, s in enumerate(c["trace"], 1)]
        if e.get("owners"):
            out += ["", "Owners who should look: " + ", ".join(e["owners"])]
        out += [""]
    return out


def fix_pr(data, n):
    items, err = pick(failing(data), n)
    if err:
        return [err]
    out = []
    for e in items:
        c = data["claims"].get(e["key"], {})
        if c.get("fix"):
            out += [f"**{name_of(c, e['key'])}:** {c['fix']}"]
        elif e["head"] == "absent":
            out += [f"**{name_of(c, e['key'])}:** the rule was removed. Put it back, or have its owners agree to drop it."]
        else:
            out += [f"**{name_of(c, e['key'])}:** no ready-made fix. It was {e['base']} and is {e['head']} now: "
                    "restore the evidence it had (the proof, test or check named by `/tribrach why`)."]
    return out or ["Nothing failed here, so there is nothing to fix."]


def rules_pr(data):
    claims = sorted(data["claims"].items(), key=lambda kv: (LEVELS.index(kv[1].get("level")) if kv[1].get("level") in LEVELS else 0))
    changed = {e["key"] for e in data["changed"]}
    out = [f"{len(claims)} claims, weakest first:", "", "| Rule | Claim | Level here | Changed |", "|---|---|---|---|"]
    out += [f"| {name_of(c, k).replace('|', '/')} | {str(c.get('subject', '')).replace('|', '/')} | "
            f"{c.get('level', '?')} | {'yes' if k in changed else ''} |" for k, c in claims]
    return out


def why_issue(data, n):
    t = data["triage"]
    out = [f"Triage says **{t.get('outcome')}** ({t.get('verdict', '').replace('-', ' ')}, "
           f"{t.get('confidence', {}).get('level', '?')} confidence) because:", ""]
    out += [f"- {e}" for e in t.get("evidence", [])]
    race = t.get("atOnce")
    if race:
        out += ["", f"It reproduces when operations run at once ({race['variant']}):", ""]
        out += [f"{i}. {s}" for i, s in enumerate(race["trace"], 1)] + [f"{len(race['trace']) + 1}. ends there: {race['problem']}"]
    for r in data.get("rules", []):
        variant = f"{r['subject']}: " if r.get("subject") else ""
        out += ["", f"Rule it breaks: **{name_of(r)}** ({variant}{r.get('level')}, {r.get('source')})"]
    return out


def fix_issue(data, n):
    t = data["triage"]
    race = t.get("atOnce") or {}
    if race.get("fix"):
        return [f"**Fix:** {race['fix']}"]
    fixes = [f"**{name_of(r)}:** {r['fix']}" for r in data.get("rules", []) if r.get("fix")]
    if fixes:
        return fixes
    if t.get("verdict") == "code-bug":
        return ["No ready-made fix, but the replay in the digest above is a failing test case: "
                "make the app pass it and the bug is fixed."]
    return [f"Triage found no bug to fix here ({t.get('verdict', '').replace('-', ' ')})."]


def rules_issue(data):
    rules = data.get("rules", [])
    if not rules:
        return ["Triage didn't tie this report to any rule in the project's evidence report."]
    return ["Rules this report touches:", ""] + [f"- **{name_of(r)}**: {r.get('level')} ({r.get('source')})" for r in rules]


def answer(event, comments, bot):
    comment = event.get("comment", {})
    if (comment.get("user") or {}).get("type") == "Bot":
        return ""
    found = command(comment.get("body"))
    if not found:
        return ""
    name, n = found
    who = (comment.get("user") or {}).get("login")
    lines = [f"> `/tribrach{(' ' + name) if name != 'unknown' else ''}{(' ' + str(n)) if n else ''}`" + (f" (@{who})" if who else ""), ""]
    if name in ("help", "unknown"):
        if name == "unknown":
            lines += ["I don't know that command.", ""]
        return "\n".join(lines + HELP) + "\n"
    data = None
    bots = {b.strip() for b in bot.split(",") if b.strip()}
    for c in comments:
        if (c.get("user") or {}).get("login") in bots:
            data = unblock(c.get("body")) or data
    if data is None:
        where = "pull request" if event.get("issue", {}).get("pull_request") else "issue"
        return "\n".join(lines + [f"No Tribrach check has run on this {where} yet, so I have nothing to go on. "
                                  "Push a commit (or edit the issue) and ask again."]) + "\n"
    if data["kind"] == "pr":
        body = {"why": lambda: why_pr(data, n), "fix": lambda: fix_pr(data, n), "rules": lambda: rules_pr(data)}[name]()
    else:
        body = {"why": lambda: why_issue(data, n), "fix": lambda: fix_issue(data, n), "rules": lambda: rules_issue(data)}[name]()
    return "\n".join(lines + body).rstrip() + "\n\n" + HINT + "\n"


if __name__ == "__main__":
    def arg(name, default=None):
        return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default
    load = lambda p: json.load(open(p))
    a = sys.argv[1:]
    if a[:2] == ["pack", "pr"] and len(a) >= 4:
        print(HINT + "\n" + block(pack_pr(load(a[2]), load(a[3]))))
    elif a[:2] == ["pack", "issue"] and len(a) >= 3:
        res = next(json.loads(l) for l in open(a[2]) if l.startswith("{"))
        print(HINT + "\n" + block(pack_issue(res, load(a[3]) if len(a) > 3 and a[3] else None)))
    elif a[:1] == ["answer"] and len(a) >= 3:
        sys.stdout.write(answer(load(a[1]), load(a[2]), arg("--bot", "github-actions[bot]")))
    else:
        sys.exit(__doc__)
