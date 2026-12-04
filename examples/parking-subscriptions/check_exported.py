"""Checks exported/ (run by check.sh after `lake build`):

1. the committed files are what the build writes (compared as JSON);
2. a JSON Schema validator agrees with Lean on every mutated message in
   verdicts/;
3. every exchange's request fits the request schema exactly when its status
   is 200, and every response fits the response schema.
"""
import json, pathlib, re, subprocess, sys

import jsonschema
from jsonschema import ValidationError

bad = 0
for p in sorted(pathlib.Path("exported").rglob("*.json")):
    old = subprocess.run(["git", "show", f"HEAD:./{p}"], capture_output=True, text=True)
    if old.returncode != 0 or json.loads(old.stdout) != json.loads(p.read_text()):
        bad += 1
        print(f"FAIL {p} is not committed as built")
if not bad:
    print("ok   exported/ matches the build")


def pattern(validator, regex, instance, schema):
    # ECMA-262: $ matches only at the very end; Python's also before a final newline.
    if isinstance(instance, str) and re.search(regex[:-1] + r"\Z" if regex.endswith("$") else regex, instance) is None:
        yield ValidationError(f"{instance!r} does not match {regex!r}")


def x_tribrach(validator, value, instance, schema):
    # Bounds on whole numbers written as decimal strings.
    if isinstance(instance, str) and re.fullmatch(r"0|-?[1-9][0-9]*", instance):
        n = int(instance)
        if "minimum" in value and n < value["minimum"]:
            yield ValidationError(f"{n} is below {value['minimum']}")
        if "maximum" in value and n > value["maximum"]:
            yield ValidationError(f"{n} is above {value['maximum']}")


Validator = jsonschema.validators.extend(jsonschema.Draft202012Validator,
                                         {"pattern": pattern, "x-tribrach": x_tribrach})
schemas = {p.name[:-5]: Validator(json.loads(p.read_text()))
           for p in pathlib.Path("exported/schemas").glob("*.json")}

for p in sorted(pathlib.Path("exported/verdicts").glob("*.json")):
    doc = json.loads(p.read_text())
    v = schemas[doc["schema"].rsplit("/", 1)[1][:-5]]
    wrong = [c for c in doc["cases"] if v.is_valid(c["doc"]) != c["accept"]]
    bad += len(wrong)
    for c in wrong[:10]:
        print(f"FAIL {p.name}: validator says {not c['accept']} for {json.dumps(c['doc'])}")
    print(f"{'ok  ' if not wrong else 'FAIL'} {p}: validator agrees on {len(doc['cases']) - len(wrong)} of {len(doc['cases'])}")

for p in sorted(pathlib.Path("exported/exchanges").glob("*.json")):
    doc = json.loads(p.read_text())
    stem = f"{doc['contract']}.v{doc['version']}"
    before = bad
    for c in doc["cases"]:
        if schemas[stem + ".request"].is_valid(c["request"]) != (c["status"] == 200):
            bad += 1; print(f"FAIL {p.name} {c['id']}: request validity disagrees with status {c['status']}")
        if "response" in c and not schemas[stem + ".response"].is_valid(c["response"]):
            bad += 1; print(f"FAIL {p.name} {c['id']}: response doesn't fit its schema")
        for e in c["given"].get("earlier", []):
            if not (schemas[stem + ".request"].is_valid(e["request"]) and
                    schemas[stem + ".response"].is_valid(e["response"])):
                bad += 1; print(f"FAIL {p.name} {c['id']}: an earlier request doesn't fit")
    if bad == before:
        print(f"ok   {p}: {len(doc['cases'])} cases fit the schemas")
sys.exit(1 if bad else 0)
