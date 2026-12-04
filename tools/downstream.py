"""Point a checkout of a sibling repo at this core checkout, for the
downstream CI job (.github/workflows/downstream.yml) or a local run.

    python tools/downstream.py go   CORE GO   REV   # tribrach-go
    python tools/downstream.py data CORE DATA       # tribrach-data

`go` replaces tribrach-go's vendored copies of core (the conformance cases,
the dto-parking exports and, when tribrach-go has examples/parking-billing,
the parking-subscriptions kernels) with this checkout's and writes REV to
their CORE_REV files. `data` makes tribrach-data's lakefile require core and the
parking-postgres example from this checkout by path instead of by git
revision. Both only change the sibling checkout; nothing is committed.
"""

import pathlib
import re
import shutil
import sys


def replace_tree(src, dst, keep=()):
    kept = {k: (dst / k).read_bytes() for k in keep if (dst / k).exists()}
    if dst.exists():
        shutil.rmtree(dst)
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns("README.md"))
    for k, b in kept.items():
        (dst / k).write_bytes(b)


def point_go(core, go, rev):
    cases = go / "conformance" / "testdata" / "core"
    replace_tree(core / "tests" / "conformance", cases)
    (go / "conformance" / "testdata" / "CORE_REV").write_text(rev + "\n")
    exports = go / "examples" / "parking-services" / "core"
    replace_tree(core / "examples" / "dto-parking" / "exported", exports)
    (exports / "CORE_REV").write_text(rev + "\n")
    billing = go / "examples" / "parking-billing" / "core"
    if billing.exists():
        replace_tree(core / "examples" / "parking-subscriptions" / "exported" / "kernels", billing / "kernels")
        (billing / "CORE_REV").write_text(rev + "\n")


def point_data(core, data):
    lakefile = data / "lakefile.toml"
    text = lakefile.read_text()
    blocks = re.split(r"(?m)^(?=\[\[)", text)
    out = []
    for b in blocks:
        name = re.search(r'(?m)^name = "([^"]+)"', b)
        if b.startswith("[[require]]") and name:
            sub = re.search(r'(?m)^subDir = "([^"]+)"', b)
            path = core / sub.group(1) if sub else core
            b = re.sub(r'(?m)^(git|rev|subDir) = .*\n', "", b)
            b = b.replace(f'name = "{name.group(1)}"\n', f'name = "{name.group(1)}"\npath = "{path.resolve()}"\n', 1)
        out.append(b)
    lakefile.write_text("".join(out))
    manifest = data / "lake-manifest.json"
    if manifest.exists():
        manifest.unlink()


def main(argv):
    if len(argv) == 4 and argv[0] == "go":
        point_go(pathlib.Path(argv[1]), pathlib.Path(argv[2]), argv[3])
    elif len(argv) == 3 and argv[0] == "data":
        point_data(pathlib.Path(argv[1]), pathlib.Path(argv[2]))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
