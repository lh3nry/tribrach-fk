"""Reference implementation of the instrument conformance cases in
tests/conformance. Instruments must produce the same results in their own
language; this file shows the cases agree with each other and with the
schemas. Run: python tools/conformance.py"""

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
CASES = ROOT / "tests" / "conformance"
STAMP = re.compile(r"^[0-9a-f]{16}$")
PREFIX = "tribrach:"


def split_args(text):
    """Split on runs of spaces/tabs, keeping «...» groups whole."""
    args, cur, quoted = [], "", False
    for ch in text:
        if ch == "«":
            quoted = True
        elif ch == "»":
            quoted = False
        if ch in " \t" and not quoted:
            if cur:
                args.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        args.append(cur)
    return args


def parse_annotation(line):
    """One comment line (with its // marker) -> directive dict, error dict or None."""
    if not line.startswith("//"):
        return None
    body = line[2:]
    if not body.startswith(PREFIX):
        return None
    words = split_args(body[len(PREFIX):].rstrip())
    name, args = (words[0], words[1:]) if words and not body[len(PREFIX):].startswith((" ", "\t")) else ("", words)
    arity = {"link": 1, "stamp": 1, "pure": 0}
    if name not in arity:
        return {"error": "unknown-directive"}
    if len(args) < arity[name]:
        return {"error": "missing-argument"}
    if len(args) > arity[name]:
        return {"error": "extra-argument"}
    if name == "link":
        return {"directive": "link", "lean": args[0]}
    if name == "stamp":
        if not STAMP.match(args[0]):
            return {"error": "bad-stamp"}
        return {"directive": "stamp", "stamp": args[0]}
    return {"directive": "pure"}


def drift(owner, manifest, host):
    mine = [l for l in manifest if l["owner"] == owner]
    by_symbol = {(l["lean"], l["symbol"]): l for l in mine}
    names = {l["lean"] for l in mine}
    out, seen = [], set()
    for h in host:
        key = (h["lean"], h["symbol"])
        if key in by_symbol:
            seen.add(key)
            want = by_symbol[key]["stamp"]
            if "stamp" not in h:
                out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "unstamped", "want": want})
            elif h["stamp"] != want:
                out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "drift", "want": want})
            else:
                out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "ok"})
        elif h["lean"] in names:
            want = sorted(l["symbol"] for l in mine if l["lean"] == h["lean"])[0]
            out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "symbol-mismatch", "want": want})
        else:
            out.append({"lean": h["lean"], "symbol": h["symbol"], "outcome": "unknown"})
    for key, l in by_symbol.items():
        if key not in seen:
            out.append({"lean": l["lean"], "symbol": l["symbol"], "outcome": "missing"})
    return sorted(out, key=lambda f: (f["lean"], f["symbol"]))


def same(a, b):
    """JSON equality: key order ignored, numbers by value, bools aren't numbers."""
    if isinstance(a, bool) or isinstance(b, bool):
        return a is b
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return a == b
    if isinstance(a, dict) and isinstance(b, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return type(a) is type(b) and a == b


def replay(vectors, host):
    out = []
    for case in vectors["cases"]:
        got = host[case["id"]]
        result = {"case": case["id"], "outcome": "ok"}
        for i, (op, want) in enumerate(zip(case["ops"], case["states"])):
            if not same(want, got[i]):
                result = {"case": case["id"], "outcome": "differs", "step": i + 1,
                          "op": op, "want": want, "got": got[i]}
                break
        out.append(result)
    return out


def matches(regex, s):
    """ECMA-262 anchoring: Python's $ also matches before a final newline,
    so the closing $ becomes \\Z."""
    assert regex.endswith("$")
    return re.search(regex[:-1] + r"\Z", s) is not None


def _in_set(items, c):
    return any(c == it if isinstance(it, str) else it[0] <= c <= it[1] for it in items)


def _banned(ban, rest):
    if "startsWith" in ban:
        return rest.startswith(ban["startsWith"])
    return ban["segment"] in rest.split(ban["sep"])


def tree_steps(t, s, i):
    """Every position the pattern tree can stop at, starting from s[i]."""
    if "lit" in t:
        return {i + len(t["lit"])} if s.startswith(t["lit"], i) else set()
    if "set" in t or "notSet" in t:
        neg = "notSet" in t
        return {i + 1} if i < len(s) and _in_set(t["notSet" if neg else "set"], s[i]) != neg else set()
    if "seq" in t:
        front = {i}
        for r in t["seq"]:
            front = {k for j in front for k in tree_steps(r, s, j)}
        return front
    if "alt" in t:
        return {k for r in t["alt"] for k in tree_steps(r, s, i)}
    if "rep" in t:
        lo, hi = t["min"], t["max"]
        out, front, n = set(), {i}, 0
        while front:
            if n >= lo:
                out |= front
            if hi is not None and n == hi:
                break
            # A round that consumes nothing adds nothing once min is met.
            front = {k for j in front for k in tree_steps(t["rep"], s, j) if k > j or n < lo}
            n += 1
        return out
    if "without" in t:
        return set() if any(_banned(b, s[i:]) for b in t["bans"]) else tree_steps(t["without"], s, i)
    raise ValueError(f"unknown pattern tree node {t}")


def tree_matches(tree, s):
    """The generic matcher instruments implement over patterns.json trees."""
    return len(s) in tree_steps(tree, s, 0)


def real_date(s):
    """The YYYY-MM-DD at the start of s exists (proleptic Gregorian)."""
    try:
        y, m, d = int(s[0:4]), int(s[5:7]), int(s[8:10])
    except ValueError:
        return False
    leap = (y % 4 == 0 and y % 100 != 0) or y % 400 == 0
    days = [31, 29 if leap else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    return 1 <= m <= 12 and 1 <= d <= days[m - 1]


def utc_year_in_range(s):
    """An instant's time in UTC still has a four-digit year."""
    if len(s) <= 20:
        return True
    try:
        secs = int(s[11:13]) * 3600 + int(s[14:16]) * 60 + int(s[17:19])
        off = int(s[20:22]) * 3600 + int(s[23:25]) * 60
        date = (int(s[0:4]), int(s[5:7]), int(s[8:10]))
    except ValueError:
        return True  # not an instant's shape; the tree decides
    if s[19] == "+":
        return date != (0, 1, 1) or off <= secs
    if s[19] == "-":
        return date != (9999, 12, 31) or secs + off < 86400
    return True


def calendar_ok(s):
    return real_date(s) and utc_year_in_range(s)


def pattern_matches(case, s):
    """What instruments check: the tree, plus the calendar where asked."""
    return tree_matches(case["tree"], s) and (not case.get("calendar") or calendar_ok(s))


class WireError(Exception):
    pass


def parse_wire(text):
    """Strict JSON: one value, no duplicate keys, no NaN; numbers kept exact."""
    import decimal

    def pairs(kvs):
        out = {}
        for k, v in kvs:
            if k in out:
                raise WireError(f"duplicate key {k!r}")
            out[k] = v
        return out

    def no_constant(name):
        raise WireError(f"{name} is not JSON")

    try:
        return json.loads(text, object_pairs_hook=pairs, parse_float=decimal.Decimal,
                          parse_constant=no_constant)
    except ValueError as e:
        raise WireError(str(e))


INT64 = (-(2 ** 63), 2 ** 63 - 1)
INSTANT = None  # the instant regex, read from patterns.json in main()
DECIMAL = None


def days_from_civil(y, m, d):
    """Days since 1970-01-01, proleptic Gregorian, for any year (year 0 too)."""
    y -= m <= 2
    era = y // 400
    yoe = y - era * 400
    doy = (153 * (m + (-3 if m > 2 else 9)) + 2) // 5 + d - 1
    doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
    return era * 146097 + doe - 719468


def civil_from_days(z):
    z += 719468
    era = z // 146097
    doe = z - era * 146097
    yoe = (doe - doe // 1460 + doe // 36524 - doe // 146096) // 365
    doy = doe - (365 * yoe + yoe // 4 - yoe // 100)
    mp = (5 * doy + 2) // 153
    d = doy - (153 * mp + 2) // 5 + 1
    m = mp + (3 if mp < 10 else -9)
    return yoe + era * 400 + (m <= 2), m, d


def read_instant(s):
    if not matches(INSTANT, s):
        raise WireError("not an instant")
    y, mo, d, h, mi, se = (int(s[a:b]) for a, b in ((0, 4), (5, 7), (8, 10), (11, 13), (14, 16), (17, 19)))
    t = days_from_civil(y, mo, d) * 86400 + h * 3600 + mi * 60 + se
    if s[19] != "Z":
        off = int(s[20:22]) * 3600 + int(s[23:25]) * 60
        t = t - off if s[19] == "+" else t + off
    y, mo, d = civil_from_days(t // 86400)
    r = t % 86400
    return f"{y:04d}-{mo:02d}-{d:02d}T{r // 3600:02d}:{r % 3600 // 60:02d}:{r % 60:02d}Z"


def whole(v):
    import decimal
    if isinstance(v, bool) or not isinstance(v, (int, decimal.Decimal)):
        raise WireError("want a whole number")
    if isinstance(v, decimal.Decimal):
        if v != v.to_integral_value():
            raise WireError("not whole")
        v = int(v)
    return v


def read_wire(schema, v):
    """Read v as the schema says and give back what a codec writes."""
    if "const" in schema:
        if v != schema["const"] or isinstance(v, bool):
            raise WireError("not the constant")
        return v
    if "enum" in schema:
        if not isinstance(v, str) or v not in schema["enum"]:
            raise WireError("not in the enum")
        return v
    if "oneOf" in schema:
        got = []
        for alt in schema["oneOf"]:
            try:
                got.append(read_wire(alt, v))
            except WireError:
                pass
        if len(got) != 1:
            raise WireError("not exactly one alternative")
        return got[0]
    t = schema["type"]
    if t == "boolean":
        if not isinstance(v, bool):
            raise WireError("want a boolean")
        return v
    if t == "integer":
        n = whole(v)
        if not INT64[0] <= n <= INT64[1]:
            raise WireError("outside signed 64-bit")
        if n < schema.get("minimum", n) or n > schema.get("maximum", n) or n % schema.get("multipleOf", 1):
            raise WireError("out of bounds")
        return n
    if t == "string":
        if not isinstance(v, str):
            raise WireError("want a string")
        pat = schema.get("pattern")
        if pat == DECIMAL:
            bounds = schema.get("x-tribrach", {})
            if not matches(pat, v) or not INT64[0] <= int(v) <= INT64[1] \
                    or not bounds.get("minimum", int(v)) <= int(v) <= bounds.get("maximum", int(v)):
                raise WireError("not a decimal in bounds")
            return str(int(v))
        if pat == INSTANT:
            if not calendar_ok(v):
                raise WireError("not a day that exists")
            return read_instant(v)
        if not schema.get("minLength", 0) <= len(v) <= schema.get("maxLength", len(v)):
            raise WireError("wrong length")
        if pat is not None and not matches(pat, v):
            raise WireError("pattern")
        return v
    if t == "array":
        if not isinstance(v, list) or not schema.get("minItems", 0) <= len(v) <= schema.get("maxItems", len(v)):
            raise WireError("want an array of the right length")
        return [read_wire(schema["items"], x) for x in v]
    if t == "object":
        if not isinstance(v, dict):
            raise WireError("want an object")
        props = schema["properties"]
        if any(k not in props for k in v) or any(k not in v for k in schema.get("required", [])):
            raise WireError("keys")
        return {k: read_wire(props[k], x) for k, x in v.items()}
    raise ValueError(f"schema not covered: {schema}")


def wire(schema, text):
    try:
        return {"output": read_wire(schema, parse_wire(text))}
    except WireError:
        return {"error": True}


# --- tables.json: the reference store -------------------------------------

def check_holds(check, row, patterns=None):
    """One table check on one row; every check but notNull passes on null."""
    v = row.get(check["column"])
    k = check["kind"]
    if k == "notNull":
        return v is not None
    if v is None:
        return True
    num = isinstance(v, int) and not isinstance(v, bool)
    if k == "range":
        return num and check.get("min", v) <= v <= check.get("max", v)
    if k == "multipleOf":
        return num and v % check["n"] == 0
    if k == "length":
        return isinstance(v, str) and check.get("min", 0) <= len(v) <= check.get("max", len(v))
    if k == "pattern":
        return isinstance(v, str) and pattern_matches(check, v)
    if k == "oneOf":
        return isinstance(v, str) and v in check["values"]
    if k == "equals":
        return v == check["value"] and type(v) is type(check["value"])
    if k == "shape":
        try:
            read_wire(check["schema"], v)
            return True
        except WireError:
            return False
    raise ValueError(f"unknown check {k}")


class Refused(Exception):
    def __init__(self, reason, detail):
        self.reason, self.detail = reason, detail


def key(row, cols):
    return [row.get(c) for c in cols]


def insert(tables, db, name, row, patterns):
    t = tables[name]
    cols = {c["name"] for c in t["columns"]}
    for c in row:
        if c not in cols:
            raise Refused("unknown-column", c)
    for ch in t["checks"]:
        if not check_holds(ch, row, patterns):
            raise Refused("check", ch["id"])
    rows = db[name]
    if any(key(r, t["primaryKey"]) == key(row, t["primaryKey"]) for r in rows):
        raise Refused("primary-key", ",".join(t["primaryKey"]))
    for u in t["unique"]:
        if None not in key(row, u) and any(key(r, u) == key(row, u) for r in rows):
            raise Refused("unique", ",".join(u))
    for fk in t["foreignKeys"]:
        k = key(row, fk["columns"])
        if None not in k and not any(key(r, fk["refColumns"]) == k for r in db[fk["table"]]):
            raise Refused("foreign-key", f"{','.join(fk['columns'])}->{fk['table']}")
    rows.append(dict(row))


def delete_rows(tables, db, name, gone, depth):
    if depth == 0:
        raise Refused("cascade-depth", name)
    db[name] = [r for r in db[name] if r not in gone]
    for child in tables.values():
        for fk in child["foreignKeys"]:
            if fk["table"] != name:
                continue
            refs = [key(g, fk["refColumns"]) for g in gone]
            kids = [r for r in db[child["name"]]
                    if None not in key(r, fk["columns"]) and key(r, fk["columns"]) in refs]
            if not kids:
                continue
            if fk["onDelete"] == "restrict":
                raise Refused("restrict", f"{child['name']}.{','.join(fk['columns'])}->{name}")
            if fk["onDelete"] == "setNull":
                for r in db[child["name"]]:
                    if r in kids:
                        for c in fk["columns"]:
                            r[c] = None
            else:
                delete_rows(tables, db, child["name"], kids, depth - 1)


def run_tables(spec, case, patterns):
    import copy
    tables = {t["name"]: t for t in spec["tables"]}
    db = {t["name"]: [] for t in spec["tables"]}
    for i, step in enumerate(case["steps"]):
        trial = copy.deepcopy(db)
        try:
            if "insert" in step:
                insert(tables, trial, step["insert"], step["row"], patterns)
            else:
                t = tables[step["delete"]]
                gone = [r for r in trial[step["delete"]]
                        if key(r, t["primaryKey"]) == key(step["key"], t["primaryKey"])]
                if gone:
                    delete_rows(tables, trial, step["delete"], gone, len(tables) + 1)
        except Refused as e:
            return {"refused": {"step": i, "reason": e.reason, "detail": e.detail}}
        db = trial
    return {"rows": {n: [{k: v for k, v in r.items() if v is not None} for r in rows]
                     for n, rows in db.items()}}


# --- evidence.json: combining evidence and keying claims -------------------

LEVELS = ["refuted", "unknown", "assumed", "observed", "tested", "checked", "proved"]


def level_best(ls):
    """Several pieces for one claim: a refutation wins, else the strongest."""
    if not ls:
        return "unknown"
    if "refuted" in ls:
        return "refuted"
    return max(ls, key=LEVELS.index)


def level_all(ls):
    """A claim that needs every one: the weakest decides."""
    return min(ls, key=LEVELS.index) if ls else "proved"


def claim_key(section, claim):
    return f"contract:{claim['contract']}" if "contract" in claim else f"{section}/{claim['subject']}"


def evidence_expect(doc):
    claims = [(s["name"], c) for s in doc["sections"] for c in s["claims"]]
    keys = [claim_key(n, c) for n, c in claims]
    dups = []
    for k in keys:
        if keys.count(k) > 1 and k not in dups:
            dups.append(k)
    return {"level": level_all([c["level"] for _, c in claims]), "keys": keys, "duplicates": dups}


CHANGES = ["refuted", "weaker", "revised", "removed", "added", "stronger"]


def classify(b, h):
    rank = LEVELS.index
    if h["level"] == "refuted" and b["level"] != "refuted":
        out = ["refuted"]
    elif rank(h["level"]) < rank(b["level"]):
        out = ["weaker"]
    elif rank(b["level"]) < rank(h["level"]):
        out = ["stronger"]
    else:
        out = []
    if b.get("revision") != h.get("revision") or b.get("stamp") != h.get("stamp"):
        out.append("revised")
    return out


def keyed(doc):
    return [(claim_key(s["name"], c), c) for s in doc["sections"] for c in s["claims"]]


def brief(c):
    return {"level": c["level"], "statement": c["statement"],
            **{k: c[k] for k in ("revision", "stamp") if k in c}}


def rule_matches(rule, contract):
    pat = rule["match"]
    if pat == "*":
        return True
    if contract is None:
        return False
    return contract.startswith(pat[:-1]) if pat.endswith("*") else contract == pat


def owners_of(rules, contract):
    """The last matching rule's owners (tribrach.owners.v1)."""
    hits = [r for r in rules if rule_matches(r, contract)]
    return hits[-1]["owners"] if hits else []


NEEDS_OWNER = {"weaker", "refuted", "removed", "revised"}


def evidence_diff(base, head, rules=None):
    """tribrach.evidence-diff.v1, as Tribrach.Evidence.diffJson writes it."""
    bs, hs = keyed(base), keyed(head)
    find = lambda k, cs: next((c for kk, c in cs if kk == k), None)
    entries = []
    for k, b in bs:
        h = find(k, hs)
        if h is None:
            entries.append({"key": k, "changes": ["removed"], "base": brief(b)})
        elif classify(b, h):
            entries.append({"key": k, "changes": classify(b, h), "base": brief(b), "head": brief(h)})
    for k, h in hs:
        if find(k, bs) is None:
            entries.append({"key": k, "changes": ["added"], "head": brief(h)})
    out = {"format": "tribrach.evidence-diff.v1",
           "base": {"title": base["title"], "level": evidence_expect(base)["level"]},
           "head": {"title": head["title"], "level": evidence_expect(head)["level"]},
           "counts": {c: sum(c in e["changes"] for e in entries) for c in CHANGES},
           "entries": entries}
    if rules:
        asked = set()
        for e in entries:
            claim = next(c for k, c in (keyed(head) + keyed(base)) if k == e["key"])
            owners = owners_of(rules, claim.get("contract"))
            if owners:
                e["owners"] = owners
            if NEEDS_OWNER & set(e["changes"]):
                asked |= set(owners)
        out["approvals"] = sorted(asked)
    return out


def normalize_stmt(s):
    return " ".join(s.upper().split())


def in_order(s, keywords):
    for k in keywords:
        i = s.find(normalize_stmt(k))
        if i < 0:
            return False
        s = s[i + len(normalize_stmt(k)):]
    return True


def facet_classify(fs, store, major, stmt):
    s = normalize_stmt(stmt)
    out = []
    for r in fs["rules"]:
        if r["store"] != store or ("since" in r and major < r["since"]) or ("before" in r and major >= r["before"]):
            continue
        if in_order(s, r["keywords"]) and not any(in_order(s, [k]) for k in r.get("excluding", [])):
            out.append({"rule": r["id"], "values": r["values"]})
    return out


def at_path(j, path):
    if not path:
        return j
    for k in path.split("."):
        if not isinstance(j, dict) or k not in j:
            return None
        j = j[k]
    return j


def read_findings(l, report):
    shape, tool = l["report"], l["tool"]
    arr = at_path(report, shape.get("findings", ""))
    if arr is None:
        raise ValueError(f"{tool} report has no {shape.get('findings', '')}")
    if not isinstance(arr, list):
        raise ValueError(f"{tool} report: findings are not an array")
    out = []
    for f in arr:
        line = at_path(f, shape["line"])
        if not isinstance(line, int) or isinstance(line, bool) or line < 0:
            raise ValueError(f"{tool} finding has no line at {shape['line']}")
        vals = {}
        for what in ("file", "rule", "message"):
            v = at_path(f, shape[what])
            if not isinstance(v, str):
                raise ValueError(f"{tool} finding has no {what} at {shape[what]}")
            vals[what] = v
        out.append({"file": vals["file"], "line": line, "rule": vals["rule"], "message": vals["message"]})
    return out


def facet_import(fs, l, version, files, report):
    try:
        fds = read_findings(l, report)
    except ValueError as e:
        return {"error": str(e)}
    facets_of = lambda rule: next((r["facets"] for r in l["rules"] if r["rule"] == rule), [])
    covered = [f for f in fs["facets"] if any(f["id"] in r["facets"] for r in l["rules"])]
    fls = []
    for x in files + [f["file"] for f in fds]:
        if x not in fls:
            fls.append(x)
    sections = []
    for f in covered:
        claims = []
        for file in fls:
            hits = [h for h in fds if h["file"] == file and f["id"] in facets_of(h["rule"])]
            c = {"subject": file, "statement": f["statement"], "level": "refuted" if hits else "tested",
                 "source": f"{l['tool']} report", "scope": f"{l['tool']} {version}"}
            if hits:
                safer = f" (safer: {f['safer']})" if "safer" in f else ""
                c["trace"] = [f"line {h['line']}: {h['rule']}: {h['message']}{safer}" for h in hits]
            claims.append(c)
        sections.append({"name": f["id"], "claims": claims})
    level = level_all([c["level"] for s in sections for c in s["claims"]])
    return {"findings": fds,
            "report": {"format": "tribrach.evidence.v1", "title": f"{l['tool']} {version}", "level": level, "sections": sections},
            "unmapped": [h for h in fds if not facets_of(h["rule"])]}


def facet_issues(fs):
    known = [f["id"] for f in fs["facets"]]
    out = [f"TR0811 rule {r['id']} names facet {v['facet']}, which isn't defined"
           for r in fs["rules"] for v in r["values"] if v["facet"] not in known]
    out += [f"TR0811 {l['tool']} rule {r['rule']} names facet {f}, which isn't defined"
            for l in fs["linters"] for r in l["rules"] for f in r["facets"] if f not in known]

    def dup(what, ids):
        seen = []
        for i in ids:
            if ids.count(i) > 1 and i not in seen:
                seen.append(i)
        return [f"TR0812 {what} {i} appears twice" for i in seen]
    out += dup("rule", [r["id"] for r in fs["rules"]])
    for l in fs["linters"]:
        out += dup(f"{l['tool']} rule", [r["rule"] for r in l["rules"]])
    return out


def report(label, got, want):
    ok = got == want
    print(f"{'ok  ' if ok else 'FAIL'} {label}")
    if not ok:
        print(f"     want {json.dumps(want)}\n     got  {json.dumps(got)}")
    return not ok


def main():
    failed = False
    ann = json.loads((CASES / "annotations.json").read_text())
    for c in ann["cases"]:
        failed |= report(f"annotations: {c['line']!r}", parse_annotation(c["line"]), c["expect"])
    dr = json.loads((CASES / "drift.json").read_text())
    for c in dr["cases"]:
        failed |= report(f"drift: {c['id']}", drift(dr["owner"], c["manifest"], c["host"]), c["expect"])
    rp = json.loads((CASES / "replay.json").read_text())
    failed |= report("replay: counter", replay(rp["vectors"], rp["host"]), rp["expect"])
    pt = json.loads((CASES / "patterns.json").read_text())
    for c in pt["cases"]:
        for want, key in ((True, "accept"), (False, "reject")):
            for s in c[key]:
                label = f"patterns: {c['name']} {key}s {s!r}"
                cal = not c.get("calendar") or calendar_ok(s)
                failed |= report(label + " (regex)", matches(c["regex"], s) and cal, want)
                failed |= report(label + " (tree)", pattern_matches(c, s), want)
    global INSTANT, DECIMAL
    INSTANT = next(c["regex"] for c in pt["cases"] if c["name"] == "instant")
    DECIMAL = next(c["regex"] for c in pt["cases"] if c["name"] == "decimal")
    wr = json.loads((CASES / "wire.json").read_text())
    for c in wr["cases"]:
        want = {k: c[k] for k in ("output", "error") if k in c}
        failed |= report(f"wire: {c['id']}", wire(c["schema"], c["input"]), want)
    tb = json.loads((CASES / "tables.json").read_text())
    patterns = {c["name"]: c for c in pt["cases"]}
    for c in tb["cases"]:
        failed |= report(f"tables: {c['id']}", run_tables(tb, c, patterns), c["outcome"])
    ev = json.loads((CASES / "evidence.json").read_text())
    failed |= report("evidence: levels", ev["levels"], LEVELS)
    for c in ev["combine"]:
        got = {"pieces": c["pieces"], "best": level_best(c["pieces"]), "all": level_all(c["pieces"])}
        failed |= report(f"evidence: combine {c['pieces']}", got, c)
    for c in ev["reports"]:
        failed |= report(f"evidence: {c['id']}", evidence_expect(c["report"]), c["expect"])
        failed |= report(f"evidence: {c['id']} level field", c["report"]["level"], c["expect"]["level"])
    for c in ev["diffs"]:
        failed |= report(f"evidence: diff {c['id']}", evidence_diff(c["base"], c["head"]), c["expect"])
    rules = ev["owners"]["file"]["rules"]
    for c in ev["owners"]["lookups"]:
        failed |= report(f"evidence: owners of {c['contract']}", owners_of(rules, c["contract"]), c["owners"])
    od = ev["ownedDiff"]
    failed |= report("evidence: diff with owners", evidence_diff(od["base"], od["head"], rules), od["expect"])
    sf = json.loads((CASES / "store-facets.json").read_text())
    fs = sf["facets"]
    failed |= report("store-facets: issues", facet_issues(sf["issues"]["facets"]), sf["issues"]["expect"])
    failed |= report("store-facets: no issues in the cases' facets", facet_issues(fs), [])
    for c in sf["classify"]:
        failed |= report(f"store-facets: classify {c['statement']!r}", facet_classify(fs, c["store"], c["major"], c["statement"]), c["expect"])
    for c in sf["imports"]:
        l = next(x for x in fs["linters"] if x["tool"] == c["tool"])
        failed |= report(f"store-facets: import {c['id']}", facet_import(fs, l, c["version"], c["files"], c["report"]), c["expect"])
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
