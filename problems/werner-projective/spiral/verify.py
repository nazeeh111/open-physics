"""Replay the finite Bell estimates using one or both integer calculations."""

from argparse import ArgumentParser
from contextlib import redirect_stdout
from fractions import Fraction
from hashlib import sha256
import os
from pathlib import Path
import shutil
from struct import unpack
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
COUNT = 49152
COLUMNS = 265
SCALE = (COUNT * 32768) ** 2 * 10000000
CAP = Fraction(69443951, 100000000)
ANALYTIC = Fraction(1819, 2500)
FIXED = 17950847275605121507560570
PRINTED = Fraction(81064770916460246414758987052063494053, 3125000000000)


def require(value, what):
    if not value:
        raise ValueError(what)


def inputs():
    seen = set()
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        h, path = line.split()
        require(path not in seen and Path(path).name == path, "manifest format")
        digest = sha256((HERE / path).read_bytes()).hexdigest()
        require(h == digest, ("digest", path))
        seen.add(path)
    files = {
        p.name for p in HERE.iterdir() if p.suffix in (".py", ".cpp", ".bin", ".json")
    }
    require(files == seen, "unexpected source or data file")


def compile_file(work, stem):
    cxx = os.environ.get("CXX", "c++")
    exe = work / stem
    run(
        [
            cxx,
            "-std=c++20",
            "-O3",
            "-ftrapv",
            "-Wall",
            "-Wextra",
            str(HERE / (stem + ".cpp")),
            "-o",
            str(exe),
        ],
        check=True,
        cwd=work,
    )
    return exe


def execute(work, name, output, *args):
    with (work / output).open("wb") as f:
        run([work / name, *map(str, args)], cwd=work, check=True, stdout=f)


def entry(work, first, pair):
    names = ["left", "right"] if first else ["xalt", "yalt"]
    rows = []
    for name, i in zip(names, pair, strict=True):
        require(0 <= i < COUNT, "index out of range")
        with (work / name).open("rb") as f:
            f.seek(i * 4 * COLUMNS)
            rows.append(unpack("<265i", f.read(4 * COLUMNS)))
    weights = [
        10000000,
        -6795963,
        4889024,
        -2512732,
        828163,
        -66385,
        -94595,
        47987,
        -17282,
        -13519,
        -1155,
    ]
    ranks = (3, 7, 11, 15, 19, 23, 27, 31, 35, 43, 51)
    w = [x for x, r in zip(weights, ranks, strict=True) for _ in range(r)]
    total = sum(x * y * z for x, y, z in zip(w, *rows, strict=True))
    print("Matrix entry", *pair, total)
    for r in rows:
        print("Direction", r[:3], "divided by sqrt(%d)" % sum(x * x for x in r[:3]))


def direct(work, count, standalone):
    import angular, analytic, gramprice, grid, payoff, rank, signproof, tables, potential

    require(tuple(grid.generate(work)) == payoff.WEIGHT, "weights")
    compile_file(work, "basis")
    execute(work, "basis", "Q")
    q, lo, hi = payoff.vectors(work)
    require(
        lo > Fraction("0.999999874") * SCALE and hi < Fraction("0.999999875") * SCALE,
        "unit score",
    )
    compile_file(work, "harmonics")
    execute(work, "harmonics", "harm")
    compile_file(work, "moments")
    execute(work, "moments", "gram", 0)
    tables.diagnostics(work)
    gramprice.estimate(work)
    rank.proof()
    execute(work, "moments", "signed", count)
    signproof.audit(work / "signed", count)
    print("Checking the spherical potential", flush=True)
    with (work / "strip").open("w") as f, redirect_stdout(f):
        potential.inputs(potential.M, potential.K, potential.W)
    compile_file(work, "fourier")
    execute(work, "fourier", "layers", "strip")
    potential.certify((work / "layers").read_text().splitlines())
    exe = compile_file(work, "words")
    analytic.recurrence(exe)
    if not standalone:
        angular.price(exe)


def other(work, standalone):
    import alternate, analytic, bernstein, centered, othergrid, otherprices

    othergrid.prepare(work)
    compile_file(work, "reverse")
    execute(work, "reverse", "reverse.out")
    tail, err = alternate.inputs(work)
    compile_file(work, "audit")
    execute(work, "audit", "audit.out")
    a = alternate.grams(work, tail, err)
    alternate.signs(a, work)
    bernstein.check()
    print("Checking the potential in centered coordinates", flush=True)
    with (work / "strip2").open("w") as f, redirect_stdout(f):
        centered.inputs(centered.m, centered.k, centered.w)
    compile_file(work, "cosine")
    execute(work, "cosine", "layers2", "strip2")
    centered.test(work / "layers2")
    exe = compile_file(work, "cycles")
    goals, charge = otherprices.prices(exe, standalone)
    analytic.laurent(exe, goals, charge)


def conclude(standalone):
    print("The attained sign score is", FIXED)
    require(PRINTED > Fraction("1.37438") * SCALE * ANALYTIC, "independent comparison")
    print("Classical upper bound without a search theorem", int(SCALE * ANALYTIC))
    if not standalone:
        require(PRINTED > Fraction("1.4400098") * SCALE * CAP, "printed comparison")
        require(
            Fraction(".999999874") > Fraction("1.44001005") * CAP, "unit comparison"
        )
        print("Using the cited dyadic result, classical upper bound", int(SCALE * CAP))
    require(FIXED < 173 * PRINTED / 250 < CAP * SCALE, "unresolved interval")
    print("No violation or local model at 173/250 follows from these bounds.")


def main():
    require(__debug__, "Do not disable assertions.")
    require(
        sys.byteorder == "little" and sys.version_info >= (3, 11),
        "use little endian Python 3.11+",
    )
    p = ArgumentParser(description=__doc__)
    p.add_argument("--path", choices=["direct", "other", "both"], default="both")
    p.add_argument(
        "--standalone",
        action="store_true",
        help="Omit the comparison using the cited cap theorem.",
    )
    p.add_argument(
        "--entry",
        type=int,
        nargs=2,
        metavar=("I", "J"),
        help="Only reconstruct the indicated zero-based entry and its directions.",
    )
    args = p.parse_args()
    inputs()
    data = HERE / "signs.bin"
    count, tail = divmod(data.stat().st_size, COUNT // 4)
    require(tail == 0 and count == 433, "sign array length")
    for branch in ("direct", "other") if args.path == "both" else (args.path,):
        print("Starting", branch, flush=True)
        with TemporaryDirectory(prefix="spiral-", ignore_cleanup_errors=True) as temp:
            work = Path(temp).resolve()
            shutil.copyfile(data, work / "signs")
            if args.entry is not None:
                if branch == "direct":
                    import grid

                    grid.generate(work)
                    name = "basis"
                else:
                    import othergrid

                    othergrid.prepare(work)
                    name = "reverse"
                compile_file(work, name)
                execute(work, name, "out")
                entry(work, branch == "direct", args.entry)
            elif branch == "direct":
                direct(work, count, args.standalone)
            else:
                other(work, args.standalone)
        print("Completed", branch, flush=True)
    if args.entry is None:
        conclude(args.standalone)


if __name__ == "__main__":
    main()
