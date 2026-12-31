"""Collect pinned imports from a clean build, without sources, Git or credentials."""
from hashlib import file_digest
from pathlib import Path
import json
import os
import re
import shutil
import sys


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def build(lib, root, rev):
    lib.mkdir(mode=0o700)
    check(re.fullmatch("[a-f0-9]{40}", rev), "revision")
    manifest = {}
    for part in (root/"search-path.txt").read_text().strip().split(os.pathsep):
        origin = (root/part).resolve()
        if not origin.is_relative_to(root):
            continue  # The compiler supplies its own standard library.
        check(origin.is_relative_to(root/".lake"), origin)
        for f in sorted(origin.rglob("*.olean")):
            dest = lib/f.relative_to(origin)
            check(f.resolve().is_relative_to(root) and not dest.exists(), f)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f, dest)
            manifest[str(dest.relative_to(lib))] = digest(dest)
    for name in ("ArchiveTable", "RowIntervals", "RowParts", "MatrixTable", "DirectionTable"):
        check("CQC/"+name+".olean" in manifest, name)
    check("Mathlib/Data/List/FinRange.olean" in manifest, "missing mathlib")
    check(not any("ProofDisk" in n or "ProofMatrix" in n for n in manifest), "precomputed decision")
    content = dict(revision=rev, files=manifest, lake=digest(root/"lake-manifest.json"))
    file = lib/"imports.json"
    file.write_text(json.dumps(content, sort_keys=True, indent=1)+"\n")
    print("Library", digest(file), "contains", len(manifest), "compiled imports.", flush=True)


def verify(lib, rev, pin):
    file = lib/"imports.json"
    check(digest(file) == pin, "dependency manifest digest")
    data = json.loads(file.read_text())
    check(data["revision"] == rev, "wrong build")
    check(digest(Path(__file__).resolve().parents[1]/"lake-manifest.json") == data["lake"], "Lake lock")
    actual = {}
    for f in lib.rglob("*"):
        check(not f.is_symlink(), f)
        if f.is_file() and f != file:
            check(f.suffix == ".olean", f)
            actual[str(f.relative_to(lib))] = digest(f)
    check(actual == data["files"], "missing, changed or extra module")


if __name__ == "__main__":
    build(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), sys.argv[3])
