"""Check the projective Bell witness for the Werner state at 173/250."""

import os
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, as_completed
from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import records
from records import ROOT, require


def geometry(methods, data):
    import cover
    import latitude
    import triangles

    rows = [r[1] for r, _ in data]
    expected = tuple((a, d) for a, b, d in latitude.THRESHOLDS if d)
    require(
        cover.BANDS == ((0, 18500),) + expected[1:]
        and tuple(reversed(triangles.SLICES)) == cover.BANDS,
        "consistent threshold table",
    )
    require(cover.END == triangles.H == 523599000, "phase endpoint")
    if 1 in methods:
        (nodes, leaves, depth), left = cover.check(rows)
        require(not left and nodes >= leaves > 0, "rectangle coverage")
        print(
            "Rectangle coverage:",
            nodes,
            "nodes,",
            leaves,
            "leaves, depth",
            depth,
            flush=True,
        )
    if 2 in methods:
        n, d = triangles.verify_domain(rows)
        print("Triangle coverage:", n, "nodes, depth", d, flush=True)


def entry(i, j, data):
    import confirm
    import quadrature

    n = quadrature.N**2
    require(0 <= i < n and 0 <= j < n, "setting index")
    z = quadrature.entry(data, i, j)
    require(
        z
        == confirm.direct(data, i, j)
        == confirm.direct(data, j, i)
        == quadrature.entry(data, j, i),
        ("entry", i, j),
    )
    return z


def matrix(methods):
    import confirm
    import quadrature

    data = quadrature.load()
    # Compare direct rational evaluation with scaled integers, including
    # diagonal, quadrant boundaries, negative scores, and both index orders.
    N = quadrature.N
    require(N == confirm.D == 2048, "quadrature size")
    pairs = {
        (i, j)
        for i in [0, 1, 2 * N - 1, 2 * N, N * N - 2 * N, N * N - 1]
        for j in [
            0,
            N // 2,
            N,
            3 * N // 2,
            2 * N - 1,
            2 * N,
            N * N - 1,
            N * N - 2 * N,
            N * N - N,
        ]
    }
    pairs.update(((210948, 1407903), (2 * N + 1, N * N - 1), (N * 775 + 1, 77536)))
    values = [entry(i, j, data) for i, j in sorted(pairs)]
    require(
        min(values) < 0 < max(values)
        and entry(4190208, 4192256, data) == -192398034936,
        "sign and floor",
    )
    print(
        "Integer and rational entry formulas agree on",
        len(pairs),
        "pairs and their transposes.",
        flush=True,
    )
    c = (2**80 * 691999) // 10**6 + 2**45
    q = 2**80 * F(4196350, 4196353) ** 2 - 2**45
    for k in methods:
        u, b = (quadrature.check_data if k == 1 else confirm.check)(data)
        require(q == u and c == b, ("matrix calculation", k))
        print("Finite calculation", k, "passed.", flush=True)
    gap = 173 * q - 250 * c
    require(
        gap == F(55991375758124702711556903012226, 17609378500609) > 0,
        "strict violation",
    )
    print(
        "Conditional on the spherical sign bound, Q >=",
        q,
        "C <=",
        c,
        "173Q-250C >=",
        gap,
        flush=True,
    )


def compile_programs(methods, folder):
    programs = {}
    for j, path in [(1, "primary/replay.cpp"), (2, "independent/audit.cpp")]:
        if j not in methods:
            continue
        fn = ROOT / path
        exe = folder / f"path{j}"
        run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++20",
                "-O3",
                "-fno-fast-math",
                "-ffp-contract=off",
                "-ftrapv",
                fn,
                "-o",
                exe,
            ],
            check=True,
        )
        programs[j] = exe
    return programs


def chart(exe, folder, i, record, path):
    name = folder / f"{path}_{i:04d}.txt"
    name.write_bytes(records.text(record))
    proc = run([exe, name], capture_output=True, text=True, check=False)
    if proc.returncode:
        raise AssertionError((path, i, proc.returncode, proc.stdout, proc.stderr))
    require(not proc.stderr and proc.stdout.startswith(str(name) + " "), ("output", i))
    v = proc.stdout[len(str(name)) + 1 :].split()
    require(
        v[:2] == [("pass" if path == 1 else "accept"), "billionths"],
        ("replay", path, i),
    )
    upper = int(v[2])
    require(upper <= 691999000, ("comparison", path, i))
    name.unlink()
    return upper


def atlas(methods, data, jobs, chosen):
    selected = list(range(len(data))) if chosen is None else sorted(set(chosen))
    require(selected and selected[0] >= 0 and selected[-1] < len(data), "index")
    with TemporaryDirectory(prefix="werner-charts-") as temp:
        folder = Path(temp)
        programs = compile_programs(methods, folder)
        for path, exe in programs.items():
            order = sorted(selected, key=lambda i: len(data[i][1]), reverse=True)
            results = {}
            rejected = []
            with ThreadPoolExecutor(max_workers=jobs) as pool:
                submitted = {
                    pool.submit(chart, exe, folder, i, data[i], path): i for i in order
                }
                for job in as_completed(submitted):
                    i = submitted[job]
                    try:
                        results[i] = job.result()
                    except (AssertionError, OSError, ValueError) as exc:
                        rejected.append(i)
                        print("Failed", path, i, repr(exc), flush=True)
                        continue
                    print(
                        "Path",
                        path,
                        "record",
                        i,
                        "upper in billionths",
                        results[i],
                        flush=True,
                    )
            require(not rejected, ("records failed", path, sorted(rejected)))
            require(sorted(results) == selected, "incomplete record check")
            print(
                "Path",
                path,
                "checked",
                len(results),
                "records, largest upward rounding",
                max(results.values()),
                "billionths.",
                flush=True,
            )


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--part", choices=["inputs", "finite", "latitude", "cover", "charts"]
    )
    parser.add_argument("--path", choices=["first", "second", "both"], default="both")
    parser.add_argument(
        "--jobs", type=int, default=2, help="concurrent independent chart processes"
    )
    parser.add_argument(
        "--record", type=int, action="append", help="check a single record (can repeat)"
    )
    parser.add_argument("--entry", nargs=2, type=int, metavar=("ROW", "COLUMN"))
    args = parser.parse_args()
    if args.entry is not None:
        import quadrature

        require(args.record is None and args.part is None, "incompatible options")
        print(entry(*args.entry, quadrature.load()))
        return
    if args.record is not None:
        require(args.part in (None, "charts"), "use --record only for charts")
        args.part = "charts"
    require(1 <= args.jobs <= 32, "worker count")
    methods = {"both": [1, 2], "first": [1], "second": [2]}[args.path]
    records.digest()
    records.constants()
    data = records.read()
    if args.part in (None, "cover"):
        geometry(methods, data)
    if args.part in (None, "finite"):
        matrix(methods)
    if args.part in (None, "latitude"):
        import latitude

        latitude.check(methods)
    if args.part in (None, "charts"):
        atlas(methods, data, args.jobs, args.record)
    if args.part is None and methods == [1, 2]:
        print(
            "Both verifications passed. The single-copy projective Werner state at v=173/250 is Bell-nonlocal."
        )
    else:
        print(
            "Selected checks passed. The full replay requires all parts and both paths."
        )


if __name__ == "__main__":
    main()
