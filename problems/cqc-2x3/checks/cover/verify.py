"""Compare the archive, replay its exact checks and optionally build it."""

import argparse
import os
import subprocess
import sys
import tarfile
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[1] / "paper"
ARCHIVE = PAPER / "arxiv" / "cover.tar.gz"
MEMBERS = {
    "cover.tex": PAPER / "cover.tex",
    **{"anc/" + filename: HERE / filename for filename in (
        "auxiliary.py", "cap.py", "controls.py", "cover.cpp", "coverdata.py",
        "disk.hpp", "domain.py", "endpoints.py", "examples.py", "grams.py",
        "identities.py", "interval.hpp", "margin.py", "margindata.py",
        "matrices.hpp", "replay.py",
        "small.gz", "small.py", "small_scalar.py", "vertical.py",
    )},
    **{"anc/" + str(path.relative_to(HERE)):path
       for name in ("grams","endpoints","tiles")
       for path in sorted((HERE/name).glob("*.gz"))},
}


def require(test, why):
    if not test:
        raise ValueError(why)


def extract(root):
    expected = {}
    for line in (HERE / "inputs.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(name in MEMBERS and name not in expected, "manifest entry " + name)
        expected[name] = digest
    require(expected.keys() == MEMBERS.keys(), "incomplete manifest")
    seen = set()
    with tarfile.open(ARCHIVE, "r:gz") as arc:
        for item in arc:
            name = item.name
            require(
                name in expected and name not in seen and item.isreg(),
                "unexpected member " + name,
            )
            seen.add(name)
            data = MEMBERS[name].read_bytes()
            require(sha256(data).hexdigest() == expected[name], "digest for " + name)
            require(
                item.size == len(data) and arc.extractfile(item).read() == data,
                "source differs in archive for " + name,
            )
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(data)
    require(seen == set(expected), "incomplete archive")
    print(
        f"The TeX source and {len(MEMBERS)-1} ancillary files match the archive and manifest.",
        flush=True,
    )


def build(root):
    env = dict(
        os.environ, SOURCE_DATE_EPOCH="1797811200", FORCE_SOURCE_DATE="1", TZ="UTC"
    )
    for _ in range(3):
        result = subprocess.run(
            [
                "pdflatex",
                "-no-shell-escape",
                "-interaction=nonstopmode",
                "-halt-on-error",
                "-file-line-error",
                "cover.tex",
            ],
            cwd=root,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            env=env,
            check=False,
        )
        require(result.returncode == 0, result.stdout[-2400:])
    log = (root / "cover.log").read_text(errors="replace")
    for line in log.splitlines():
        require(
            not any(
                x in line
                for x in (
                    "Overfull",
                    "Underfull",
                    "Missing character:",
                    "LaTeX Warning:",
                    "Package hyperref Warning:",
                    "undefined references",
                    "multiply defined",
                )
            ),
            line,
        )
    pdf = (root / "cover.pdf").read_bytes()
    require(pdf.startswith(b"%PDF-"), "invalid PDF")
    print(next(x for x in log.splitlines() if x.startswith("Output written")))
    print("Built PDF SHA-256", sha256(pdf).hexdigest(), flush=True)
    return pdf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--replay", action="store_true", help="run all the integer checks"
    )
    parser.add_argument(
        "--build", action="store_true", help="compile in a temporary directory"
    )
    parser.add_argument(
        "--compare",
        action="store_true",
        help="also require byte-identical PDF (same TeX installation)",
    )
    parser.add_argument("--jobs", type=int, default=1, choices=range(1,9),
                        help="simultaneous interval workers for --replay")
    parser.add_argument("--lean-data", action="store_true",
                        help="compare the generated integer data with the companion Lean source")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cover-") as tmp:
        root = Path(tmp)
        extract(root)
        if args.lean_data:
            for script, target in (("coverdata.py","CoverData.lean"),
                                   ("margindata.py","CoverMarginData.lean")):
                expected = PAPER.parent / "lean" / "CQC" / target
                result = subprocess.check_output(
                    [sys.executable, "-I", "-B", script], cwd=root/"anc",
                )
                require(result == expected.read_bytes(), "Lean data differ in " + target)
                print("Regenerated", target, "from the archived data.", flush=True)
        if args.replay:
            subprocess.run(
                [sys.executable, "-I", "-B", "-u", "replay.py", "--jobs", str(args.jobs)],
                cwd=root / "anc", check=True,
            )
        if args.build or args.compare:
            pdf = build(root)
            if args.compare:
                require(
                    pdf == (PAPER / "cover.pdf").read_bytes(),
                    "different PDF bytes",
                )
                print("Identical PDF.")


if __name__ == "__main__":
    main()
