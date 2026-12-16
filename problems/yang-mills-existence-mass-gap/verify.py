#!/usr/bin/env python3
"""Recheck the Yang--Mills research package. Standard library only.

Default checks use the local inventory and all top-level finite controls.
--papers needs TeX Live; --lean needs the pinned project dependencies.
No build of a third-party Yang--Mills proof is attempted by this script.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tarfile
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
AUDIT = BASE / "audit"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(test, why):
    if not test:
        raise ValueError(why)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def paper_files():
    return sorted(p for p in (BASE / "paper").glob("*.tex")
                  if re.search(rb"\\documentclass(?:\[[^]]*\])?\{amsart\}", p.read_bytes()))


def finite_files():
    return sorted(p for p in BASE.glob("*.py") if p.name != Path(__file__).name)


def verify_release():
    manifest = json.loads((AUDIT / "release.json").read_text())
    files = manifest["sha256"]
    for name, expected in files.items():
        p = BASE / name
        check(p.is_file() and p.resolve().is_relative_to(BASE), "Missing or external file " + name)
        check(digest(p) == expected, "Content changed in " + name)
    papers = paper_files()
    check(set(manifest["pages"]) == {p.stem for p in papers}, "Unexpected manuscript list")
    check({p.name for p in finite_files()} == set(manifest["controls"]), "Unexpected controls")
    check({p.name for p in (BASE / "lean").glob("*.lean")} == set(manifest["lean"]),
          "Unexpected Lean source files")
    for p in papers:
        ar = p.parent / "arxiv" / (p.stem + ".tar.gz")
        pdf = p.with_suffix(".pdf")
        for filename in (p, pdf, ar):
            check(str(filename.relative_to(BASE)) in files, "Missing digest for " + filename.name)
        with tarfile.open(ar, "r:gz") as archive:
            entries = archive.getmembers()
            check(len(entries) == 1 and entries[0].name == p.name and entries[0].isfile(),
                  "Non-standalone package " + ar.name)
            check(archive.extractfile(entries[0]).read() == p.read_bytes(),
                  "Stale source package " + ar.name)
        data = pdf.read_bytes()
        check(data.startswith(b"%PDF-") and data.rstrip().endswith(b"%%EOF"), pdf.name)
    for p in (BASE / "lean").glob("*.lean"):
        txt = p.read_text()
        check(not re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^\s*(?:axiom|opaque)\b",
                            txt, re.M), "Unchecked Lean declaration in " + p.name)
        check(len(re.findall(r"^#print axioms\b", txt, re.M)) == manifest["lean"][p.name],
              "Audit count changed for " + p.name)
    print("Verified", len(files), "file digests,", len(papers), "source archives,",
          sum(manifest["pages"].values()), "recorded PDF pages and",
          sum(manifest["lean"].values()), "scheduled Lean axiom reports.", flush=True)


def controls(cache=None):
    """Optional cache for local restarts. Never enable it for an independent replay."""
    tasks = finite_files()
    failed = []
    if cache is not None:
        cache.mkdir(parents=True, exist_ok=True)
    for p in tasks:
        key = digest(p) + "-" + sys.implementation.cache_tag
        record = cache / (p.stem + ".json") if cache is not None else None
        if record and record.exists() and json.loads(record.read_text())["key"] == key:
            print("Previously checked", p.name, flush=True)
            continue
        run = sp.run([sys.executable, "-I", "-B", p.name], cwd=BASE, stdout=sp.PIPE,
                     stderr=sp.STDOUT, text=True)
        if run.returncode:
            print("FAILED", p.name, run.stdout, flush=True)
            failed.append(p.name)
            continue
        print("Passed", p.name, flush=True)
        if record:
            record.write_text(json.dumps(dict(key=key, output=run.stdout), indent=2) + "\n")
    check(not failed, "Controls failed " + str(failed))
    print("All", len(tasks), "finite control programs passed.", flush=True)


def check_lean_log(output, expected):
    check(not re.search(r"(?:^|\s)(warning|error):|sorryAx|native_decide", output, re.M),
          "Lean diagnostics or unverified declaration in the build")
    # Lean prints a separate sentence for proofs with no axiom dependencies.
    hits = re.findall(
        r"'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
        output, re.M)
    check(len(hits) == expected, f"Expected {expected} axiom reports, found {len(hits)}")
    check(len(set(name for name, _ in hits)) == len(hits), "Duplicate Lean reports")
    for name, axes in hits:
        extra = {ax.strip() for ax in axes.split(",") if ax.strip()} - ALLOWED
        check(not extra, f"{name} uses additional axioms {extra}")
    print("Passed", len(hits), "Lean axiom reports.", flush=True)


def lean(lake):
    source = BASE / "lean"
    deps = source / ".lake" / "packages"
    check((deps / "mathlib").exists(), "Obtain the pinned dependencies in lean/ first")
    packages = json.loads((source / "lake-manifest.json").read_text())["packages"]
    for pkg in packages:
        parent = deps / pkg["name"]
        revision = sp.check_output(["git", "rev-parse", "HEAD"], cwd=parent, text=True).strip()
        check(revision == pkg["rev"], "Wrong dependency revision " + pkg["name"])
        status = sp.check_output(["git", "status", "--porcelain", "--untracked-files=no"],
                                 cwd=parent, text=True)
        check(not status, "Changed dependency " + pkg["name"])
    expected = sum(p.read_text().count("#print axioms") for p in source.glob("*.lean"))
    with TemporaryDirectory(prefix=".lean-verify-", dir=BASE, ignore_cleanup_errors=True) as temp:
        build = Path(temp)
        for p in [*source.glob("*.lean"), source / "lakefile.toml", source / "lake-manifest.json",
                  source / "lean-toolchain"]:
            shutil.copyfile(p, build / p.name)
        (build / ".lake").mkdir()
        (build / ".lake" / "packages").symlink_to(deps.resolve(), target_is_directory=True)
        output = ""
        for argv in ([lake, "build"], [lake, "env", "lean", "-DwarningAsError=true",
                                       "WardAcceptance.lean"]):
            run = sp.run(argv, cwd=build, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            output += run.stdout + "\n"
        check_lean_log(output, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory-only", action="store_true", help="skip the Python controls")
    parser.add_argument("--papers", action="store_true", help="compile every stand-alone source")
    parser.add_argument("--match", action="store_true", help="also compare rebuilt PDFs byte for byte")
    parser.add_argument("--lean", action="store_true", help="rebuild all local Lean modules")
    parser.add_argument("--lake", default="lake", help="path to the Lake executable")
    args = parser.parse_args()
    verify_release()
    if not args.inventory_only:
        controls()
    if args.papers or args.match:
        sp.run([sys.executable, "-B", "build.py"] + (["--match"] if args.match else []),
               cwd=BASE / "paper", check=True)
    if args.lean:
        lean(args.lake)
    print("Selected checks passed. These tests do not establish a Yang--Mills mass gap.")


if __name__ == "__main__":
    main()
