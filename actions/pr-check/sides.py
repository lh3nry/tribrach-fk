"""Which side of a merge brought what: for each claim the pull request
fails on, its level on the base, on each merged branch alone, and together.

    python3 sides.py diff.json base.json head.json fail-on LABEL=report.json ...

Writes a Markdown section to stdout (nothing when no claim failed). Claims
are matched as core's `Claim.key` does: by contract id when they have one,
otherwise by section and subject.
"""
import json
import sys


def levels(report):
    out = {}
    for sec in report.get("sections", []):
        for c in sec.get("claims", []):
            plain = f"{sec.get('name')}/{c.get('subject')}"
            out[f"contract:{c['contract']}" if c.get("contract") else plain] = c
            out.setdefault(plain, c)
    return out


def level(claims, key):
    c = claims.get(key)
    return c.get("level", "?") if c else "absent"


def sentence(base, sides, together):
    brought = [l for l, v in sides if v != "absent" and base == "absent"]
    alone_bad = [l for l, v in sides if v in ("refuted",)]
    if alone_bad:
        return f"Already refuted on {', '.join(alone_bad)} alone."
    if together == "refuted" and all(v != "refuted" for _, v in sides):
        if len(brought) == 1:
            others = [l for l, _ in sides if l != brought[0]]
            return (f"Each side passes alone. The rule came from {brought[0]}; "
                    f"{', '.join(others)} changes what it runs against, and together they break it.")
        return "Each side passes alone; only together is it refuted."
    return ""


def main(argv):
    diff, base, head = (json.load(open(p)) for p in argv[1:4])
    fail_on = {c.strip() for c in argv[4].split(",") if c.strip()}
    sides = [(a.split("=", 1)[0], levels(json.load(open(a.split("=", 1)[1])))) for a in argv[5:]]
    b, h = levels(base), levels(head)
    rows = []
    for e in diff.get("entries", []):
        if not set(e.get("changes", [])) & fail_on:
            continue
        key = e["key"]
        claim = h.get(key) or b.get(key) or {}
        # A statement's own full stop would read ".:" before the note.
        name = (claim.get("headline") or claim.get("statement") or key).rstrip(". ")
        per = [(label, level(s, key)) for label, s in sides]
        rows.append((name, level(b, key), per, level(h, key)))
    if not rows or not sides:
        return ""
    labels = [l for l, _ in sides]
    lines = ["", "### Which side brought what", "",
             "| Claim | base | " + " | ".join(f"{l} alone" for l in labels) + " | together |",
             "| --- | --- | " + " | ".join("---" for _ in labels) + " | --- |"]
    notes = []
    for name, base_level, per, together in rows:
        lines.append(f"| {name} | {base_level} | " + " | ".join(v for _, v in per) + f" | {together} |")
        s = sentence(base_level, per, together)
        if s:
            notes.append(f"- {name}: {s}")
    return "\n".join(lines + ([""] + notes if notes else [])) + "\n"


if __name__ == "__main__":
    sys.stdout.write(main(sys.argv))
