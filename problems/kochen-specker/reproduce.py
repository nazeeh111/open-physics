#!/usr/bin/env python3
"""Generate the long traces locally and check the mathematics independently.

Run without arguments for an offline, standard-library tour. See RUN.md
for the scope, costs and additional prerequisites of the named checks.
"""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit("Use Python 3.10 or later with assertions enabled.")
ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0, str(ROOT / "tools"))
WORK = Path("scratch")
CERT = Path("cert")
BASIS = WORK / "basis26"
INDEX = CERT / "basis26.sha256"
PYTHON = (sys.executable, "-B")
checks = {}


def stage(fn):
    checks[fn.__name__] = fn
    return fn


def run(*args, **opts):
    print("+", *args, flush=True)
    return subprocess.run(list(map(str, args)), check=True, **opts)


def check(name, *args):
    run(*PYTHON, "tools/" + name + ".py", *args)


@lru_cache(None)
def build(target, source, *options):
    exe = WORK / target
    args = [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", source,
            *options, "-o", exe]
    if sys.platform != "darwin" and source.startswith("tools/") and target in {
        "boundmass", "boundread", "zeroread", "eqread", "sevenread",
        "alwaysread", "readprice", "tiecheck", "readrange", "corelink", "budgetread", "r12reader", "strong12reader", "pentread", "starread"
    }:
        args.append("-lcrypto")
    run(*args)
    return exe


def install(file, data):
    file.parent.mkdir(exist_ok=True, parents=True)
    if file.exists():
        assert file.read_bytes() == data, f"Existing file differs: {file}"
        return
    with file.open("xb") as dest:
        dest.write(data)


def publish_local(tmp, target):
    """Move one finished scratch product without replacing existing data."""
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        assert digest(tmp) == digest(target), f"Existing file differs: {target}"
    else:
        os.link(tmp, target)


def digest(file):
    h = sha256()
    with file.open("rb") as stream:
        for part in iter(lambda: stream.read(1048576), b""):
            h.update(part)
    return h.hexdigest()


def trace(path, command, data=None, keep_rows=True):
    if path.is_file() and (not keep_rows or path.with_suffix(".txt").is_file()):
        return
    with TemporaryDirectory(dir=WORK, ignore_cleanup_errors=True) as tmp:
        proof = Path(tmp) / "trace.gz"
        rows = Path(tmp) / "rows.txt"
        with rows.open("wb") as out:
            run(*command, proof, input=data, stdout=out)
        assert proof.stat().st_size
        if keep_rows:
            publish_local(rows, path.with_suffix(".txt"))
        publish_local(proof, path)
        if path.samefile(proof):
            return proof.stat()


@lru_cache(None)
def components(n):
    """Regenerate missing buckets. Verify every byte before use."""
    import replay
    inventory = replay.inventory()
    assert sys.byteorder == "little"
    bucket = {f"b{v}_{t}.bin": (2 * int(t) * int(c), h)
              for v, t, c, h in (ln.split() for ln in INDEX.read_text().splitlines())
              if int(v) <= n}
    BASIS.mkdir(exist_ok=True)
    if any(not (BASIS / f).is_file() for f in bucket):
        exe = build("store", "src/storebases.cpp")
        with TemporaryDirectory(dir=WORK, ignore_cleanup_errors=True) as tmp:
            log = run(exe, n, tmp, stdout=subprocess.PIPE).stdout
            assert {p.name for p in Path(tmp).iterdir()} == set(bucket)
            if n == 26:
                assert log == Path("results/store26.txt").read_bytes()
            for f, (size, h) in bucket.items():
                p = Path(tmp) / f
                assert p.stat().st_size == size and digest(p) == h
                publish_local(p, BASIS / f)
    for f, (size, h) in bucket.items():
        p = BASIS / f
        assert p.stat().st_size == size and digest(p) == h
    assert len(bucket) == sum(v <= n for v, t in inventory)
    print("Checked", len(bucket), "connected buckets through", n, flush=True)


@lru_cache(None)
def masses(n):
    components(n)
    exe = build("boundmass", "tools/mass.cpp")
    if n == 26:
        check("index", 26)
    run(exe, n, BASIS, INDEX)


@stage
def quick():
    """Offline tour with no compiler or external data."""
    check("check", "--upper")
    check("regression")
    check("guide")
    check("never", "--witness")
    for name in ("rigid20", "core27", "avoid", "shares", "lens", "fan", "fancheck", "eleven"):
        check(name)
    check("one", "--geometry")


@stage
def area():
    """Run both methods for the ten-basis argument."""
    check("pi_check")
    for source in ("src/caps.cpp", "src/contact.cpp", "tools/second_caps.cpp",
                   "tools/second_area.cpp"):
        run(build(Path(source).stem, source))


@stage
def angles():
    """Verify propagation and the angle inequalities."""
    for name in ("extension", "angles", "four", "fourcheck", "split_angle", "split_check"):
        check(name)
    run(build("shortlists", "src/shortlists.cpp"), 4)
    for name in ("leaf", "fourgrid"):
        run(build(name, "src/" + name + ".cpp", "-fsanitize=undefined",
                  "-fno-sanitize-recover=all"))


@stage
def planes():
    """The four-outside-bases proof and the sharp 31-ray example."""
    check("pole_check")
    check("pole_example")
    run(build("gapcheck", "tools/gap.cpp", "-fsanitize=undefined",
              "-fno-sanitize-recover=all"))


@stage
def hosts():
    """Finite label graph, uniqueness and integer box of height three."""
    for name in ("check_five", "equality", "height"):
        check(name)


def proof_stream(path, *args):
    """Decompress directly into a checker, including its end-of-input checks."""
    import lzma
    import shutil
    print("+", *args, "reading", path, flush=True)
    with lzma.open(path, "rb") as source, subprocess.Popen(
        list(map(str, args)), stdin=subprocess.PIPE
    ) as job:
        with job.stdin:
            shutil.copyfileobj(source, job.stdin, 1 << 18)
        if job.wait():
            raise subprocess.CalledProcessError(job.returncode, args)


def guarded(name, source):
    return build(name, source, "-fsanitize=undefined", "-fno-sanitize-recover=all")


@stage
def height4():
    """All integer directions through height four, with equality cases."""
    check("check", "--upper")
    check("height_four")
    reader = guarded("height4read", "tools/height4read.cpp")
    folder = CERT / "height4"
    for part in ("pin", "none"):
        proof_stream(folder / f"uniq-{part}.rup.xz", reader, folder / "cover.hex", part)


@stage
def rectangular():
    """Unequal axis lengths, reducing four terminal cases to height4."""
    check("rectangular")
    folder = CERT / "rect4"
    reader = guarded("gridread", "tools/gridread.cpp")
    run(reader, "rect", folder / "short.txt")
    for tag in ("1-1-2", "1-2-2"):
        proof_stream(folder / f"{tag}-eq.rup.xz", reader, tag, folder / f"{tag}-eq.hex")


@stage
def tilted():
    """Arbitrary invertible linear images. Also run area, height4 and rectangular."""
    folder = CERT / "skew4"
    index = folder / "list.txt"
    for name, source in (("tilt", "src/tilt.cpp"), ("tiltread", "tools/tiltread.cpp")):
        run(guarded(name, source), index)
    check("oblique")
    reader = guarded("gridread", "tools/gridread.cpp")
    proof_stream(folder / "exclusions.xz", reader, "skew", index)


@stage
def outside():
    """The box with up to seven arbitrary real exceptions."""
    build("omission", "tools/omission.cpp")
    build("pinned", "tools/omission.cpp", "-DPINS")
    build("groups", "tools/omission.cpp", "-DGROUPS")
    build("margins", "tools/margin.cpp")
    for i in (3, 4):
        build(f"outer{i}all", "tools/outer.cpp", f"-DKEX={i}", "-DHIGHIN")
    for name in ("shellhost", "shells", "outside4", "left6", "left7", "floating", "transition"):
        check(name)
    check("outercheck", "--forced")
    for k in range(3, 8):
        build(f"outer{k}", "tools/outer.cpp", f"-DKEX={k}")
        check("bridge", k)


def lists(n, first, least):
    sys.path.insert(0, str(ROOT / "src"))
    from arrangements import pieces, load
    lines = []
    for size in range(first, n + 1):
        for t in range(least, size):
            for parts in pieces(size, t):
                B = load(parts, order=False)
                row = [size, t, *(a + 32*b + 1024*c for a, b, c in B)]
                lines.append(" ".join(map(str, row)) + "\n")
    return "".join(lines).encode("ascii")


@stage
def zero():
    """Build the traces for free marks through 19 and equality at 20."""
    masses(19)
    producer = build("zeroseed", "src/zeroseed.cpp", "-lz")
    build("cosines", "tools/cosines.cpp")
    for n, first, name, reader, flags in (
        (18, 3, "seed", "zeroread", ()), (19, 19, "seed20", "eqread", ("-DSEEDEQ",))
    ):
        target = CERT / name
        data = lists(n, first, 6)
        install(target / "roots.txt", data)
        trace(target / "all.gz", [producer, 100000000, 0, 1], data)
        build(reader, "tools/zero.cpp", *flags, "-lz")
        check("never" if n == 18 else "eq20")
    check("overlap20")
    run(*PYTHON, "src/overlap20.py", 9)


@stage
def seven():
    """All twenty ways seven bases could prevent a specified mark."""
    producer = build("seedprofile", "src/seedprofile.cpp", "-lz")
    for j in range(1, 21):
        trace(CERT / "seed7" / f"t{j:02d}.gz", [producer, 100000000, j])
    build("sevenread", "tools/zero.cpp", "-DSEVEN", "-lz")
    for n in (21, 22):
        build(f"interval{n}", "tools/seveninterval.cpp", f"-DDIM={n}")
        build(f"cosines{n}", "tools/cosines.cpp", f"-DDIM={n}")
    check("finish7")


@stage
def fixed():
    """The lower bound for forcing a mark through 22 rays."""
    import one
    masses(22)
    for n, lo, hi, name, reader in one.jobs():
        flags = ("-DPRICE",) if n == 22 else ()
        producer = build(f"force{n}", "src/always.cpp", *flags, "-lz")
        build(Path(reader).name, "tools/always.cpp", *flags, "-lz")
        trace(CERT / "one" / (name + ".gz"), [producer, n, lo, hi, 100000000, 0, 1])
    check("one")


@stage
def ties():
    """Two forbidden diagonal choices. Supply the four tied-pair examples."""
    check("inputs", "ties")
    masses(20)
    folder = CERT / "tie"
    trace(folder / "all.gz", [build("tied", "src/tied.cpp", "-lz")], lists(16, 5, 2))
    producer = build("tierange", "src/tierange.cpp", "-lz")
    for n, cap in ((17, 3), (18, 3), (19, 5), (20, 5)):
        trace(folder / f"r{n}-{cap}.gz", [producer, cap], lists(n, n, 2))
    build("tiecheck", "tools/tie.cpp", "-lz")
    build("readrange", "tools/tierange.cpp", "-lz")
    check("tieproof")


@stage
def private():
    """Five bases off a private ray's perpendicular plane."""
    data = run(*PYTHON, "src/turninput.py", 30, stdout=subprocess.PIPE).stdout
    folder = CERT / "turn"
    install(folder / "parameters.txt", data)
    producer = build("turntrace", "src/turn.cpp", "-DPINS", "-lz")
    trace(folder / "proof.gz", [producer, 30, 0, 1, 10000000], data, False)
    build("azimuth", "tools/azimuth.cpp", "-lz")
    build("cosines30", "tools/cosines.cpp", "-DDIM=30")
    check("compass")


@stage
def profiles():
    """Both computations for the 11-basis restrictions."""
    for name in ("fan", "fancheck", "eleven", "elevencheck"):
        check(name)


@stage
def tenth():
    """Rational tolerances, signs and the balanced 31-ray data."""
    check("tenth")


@stage
def octic():
    """Check the two exceptional rays and the degree-eight example."""
    check("octic")


@stage
def quadratic():
    """Quadratic charts for critical sets of at most 31 rays."""
    check("fan")
    check("quadratic")


@stage
def quartic():
    """Check the conic examples with exact polynomial arithmetic."""
    check("quartic")


@stage
def freedom():
    """Two computations for the coordinate bounds after fixing a basis."""
    check("freedom")
    check("freedomcheck")


@stage
def starts():
    """The stronger ten-parameter result with a shared ray in the initial basis."""
    check("starts")
    check("startcheck")


@stage
def mirrors():
    """The nine mirror planes, with arbitrary real slopes."""
    build("faces", "src/faces.cpp")
    run(*PYTHON, "src/shortmirror.py", 7)
    check("mirrorseven")
    check("mirrors")


@stage
def nine():
    """Audit the nine-base lower bound on an impossible mark."""
    check("inputs","arcs")
    check("arcs")
    run(build("contexts","tools/contexts.cpp"))


@stage
def budget26():
    """Order 26 with eleven bases. Generate and replay the 21 trees."""
    import budget26 as price
    generator=build("budget", "src/complete.cpp", "-DELEVEN", "-DORDER", "-DFORWARD", "-lz")
    build("budgetread", "tools/budgetread.cpp", "-lz")
    words=0
    for label,(data,settings) in price.inputs().items():
        trace(price.base/f"{label}.gz", [generator], data, False)
        words+=price.verify(label,settings)
    assert words==63932488
    print("Verified all 21 trees",words,"words")


@stage
def audit_angles():
    """Public squared-cosine, forced-zero and five-cycle examples."""
    check("inputs", "angles", "rings", "geometry")
    build("cosines30","tools/cosines.cpp","-DDIM=30")
    check("tenzero")
    check("rings")
    check("allangles")


@stage
def audit_small():
    """Verify the external forced-mark graphs and cap examples."""
    check("inputs", "small", "caps")
    build("cosines", "tools/cosines.cpp")
    check("forced16")
    check("forced19")
    check("capcheck")


@stage
def audit():
    """Check public lists and checkpoints, without running external code."""
    check("inputs", "catalogue", "history", "geometry", "order28", "symmetry", "ledger")
    check("catalogue")
    check("lib_check", "cert/library/all.jsonl", 4260)
    for name in ("history", "check", "plan60", "ledger", "supp_check", "order28"):
        check(name)


@stage
def audit_products():
    """Generate and check the second full set of order-28 exclusions."""
    check("inputs","order28")
    data=Path("ref/sources/data_order28_candidates.g6")
    output=CERT/"order28/all.jsonl.xz"
    if not output.exists():
        binary=build("product","src/product.cpp")
        with TemporaryDirectory(dir=WORK,ignore_cleanup_errors=True) as temp:
            full=Path(temp)/"products.jsonl"
            result=Path(temp)/"all.jsonl.xz"
            with full.open("wb") as out:
                run(binary,data,stdout=out)
            run(*PYTHON,"src/supplement.py",full,result,data)
            publish_local(result,output)
    check("order28","--all")


@stage
def full_counts():
    """Rebuild the unfiltered and 20- and 60-pattern partition logs through order 28."""
    check("inputs","catalogue")
    check("plan60")
    workers=int(os.environ.get("KS_WORKERS","2"))
    assert workers>0
    for target,n,level,parts in [("raw27",27,8,64),("raw28",28,12,256)]:
        program=build(target,"src/bases.cpp")
        run(*PYTHON, "src/resume.py", n, level, parts, workers, program)
    check("counts",28)
    for name,flag,n,level,parts in [("control20","--plain",26,10,48),("fastpre","--rank",28,12,512)]:
        folder=WORK/("guards-"+name)
        folder.mkdir(exist_ok=True)
        run(*PYTHON,"src/compileguards.py",folder/"query.inc",flag)
        flags=["-DFILTER","-DCOMPILED","-I"+str(folder)]
        if flag=="--rank":
            flags.append("-DRANK")
        program=build(name,"src/bases.cpp",*flags)
        run(*PYTHON,"src/prerun.py",n,level,parts,workers,0,1,program)
    check("filtered","--all","--control")


def ordinary_readers():
    build("boundread", "tools/cover.cpp", "-lz")
    build("boundmass", "tools/mass.cpp")


def ordinary(p):
    import replay
    exe = (build("plan", "src/complete.cpp", "-DORDER", "-DSHARP", "-lz") if p.order
           else build("sharp25", "src/complete.cpp", "-DSHARP", "-lz"))
    proof = replay.paths(p)[0]
    return trace(proof, [exe, p.n, BASIS, 200000000, p.part, p.parts, p.lo, p.hi])


def sat25():
    import cubes
    target = CERT / "cubes/n25b11"
    exe = build("plan", "src/complete.cpp", "-DORDER", "-DSHARP", "-lz")
    trace(target / "main.gz", [exe, 25, BASIS, 10000, 0, 1, 11, 11], keep_rows=False)
    folder, _, rows, leaves = cubes.roots(25, 11)
    assert folder == target and not leaves and len(rows) == 147
    missing = [i for i in rows if not (folder / f"r{i}.gz").exists()]
    if not missing:
        return
    home = os.environ.get("CADICAL")
    if not home or not (Path(home)/"build/libcadical.a").is_file():
        raise SystemExit("Set CADICAL to the built CaDiCaL 2.1.3 source directory. See RUN.md.")
    query = WORK / "sat25.txt"
    install(query, "".join(f'{i} {n} 11 ' + " ".join(map(str, blocks)) + "\n"
                           for i, (n, blocks) in rows.items()).encode("ascii"))
    for i in missing:
        with TemporaryDirectory(dir=WORK, ignore_cleanup_errors=True) as tmp:
            # Both strategies produce ordinary checked permutation and RUP steps.
            for mode in ("trim", "all"):
                extra = ("-DTRIM",) if mode == "trim" else ()
                sat = build("sat-"+mode, "src/sparse.cpp", *extra,
                            "-I"+str(Path(home)/"src"), str(Path(home)/"build/libcadical.a"),
                            "-lz", "-pthread")
                p = Path(tmp)/(mode + ".gz")
                result = subprocess.run([sat, query, str(i), p, "3000000"], stdout=subprocess.PIPE)
                if result.returncode == 0 and not result.stdout:
                    publish_local(p, folder / f"r{i}.gz")
                    break
            else:
                raise RuntimeError(f"SAT obligation {i} not discharged. No exclusion claimed.")


@stage
def census():
    """Generate and check the mass identities through 26 rays."""
    masses(26)


@stage
def core():
    """Systems without a private ray through 26."""
    masses(26)
    reader = build("corelink", "tools/corelink.cpp")
    gen = build("cores", "src/cores.cpp")
    rows = run(gen, BASIS, 26, stdout=subprocess.PIPE).stdout.splitlines(keepends=True)
    for lo, hi, key in [(3, 25, "through25"), (26, 26, "n26")]:
        out = CERT / "core" / (key + ".g6")
        install(out, b"".join(row for row in rows if lo <= row[0]-63 <= hi))
        run(reader, lo, hi, BASIS, INDEX, out, stdout=subprocess.DEVNULL)
    check("cores", "through25", "n26")
    check("core27")


@stage
def lower():
    """Through 25. Requires CaDiCaL only for missing SAT proofs."""
    import replay
    components(26)
    ordinary_readers()
    sat25()
    for p in replay.plan(25):
        if p.n == 25 and p.lo == 11:
            continue
        ordinary(p)
    check("lower", "--through", 25)
    run(build("syntax", "tools/syntax.cpp", "-lz"), *sorted((CERT / "cubes/n25b11").glob("r*.gz")))


@stage
def pentagons():
    """Two five-cycles of bases on 26 rays. Rebuild and replay all 17 cases."""
    import pentagons as rings
    check("fan")
    check("eleven")
    check("elevencheck")
    maker = build("pentwrite", "src/pentagons.cpp", "-lz")
    reader = build("pentread", "tools/pentcheck.cpp", "-lz")
    folder = WORK / "pentagons"
    folder.mkdir(exist_ok=True)

    def generate(i):
        output = folder / f"{i}.gz"
        trace(output, [maker, i, 30000000], keep_rows=False)
        return output

    rings.run(reader, generate)


@stage
def isolated():
    """Order 26 with twelve bases including at least three isolated bases."""
    import isolation
    import twelve
    masses(26)
    build("r12reader", "tools/reserve.cpp", "-lz")
    build("strong12reader", "tools/reserve.cpp", "-DSTRONG12", "-lz")

    def generate(i):
        options = ("-DORDER", "-DFORWARD")
        if i:
            exe = build("strong12", "src/complete.cpp", *options, "-DSTRONG12", "-lz")
            args = [150000000, i - 1, twelve.total]
        else:
            exe = build("forward12", "src/complete.cpp", *options, "-lz")
            args = [35000, 0, 1]
        trace(twelve.files(i)[0], [exe, 26, BASIS, *args, 12, 12])

    isolation.verify(generate=generate)


@stage
def stars():
    """Two or more threefold rays among twelve bases. Run after isolated and nine."""
    import stars as multiple
    import twelve
    build("r12reader", "tools/reserve.cpp", "-lz")
    if not all(p.is_file() for p in twelve.files(0)[:2]):
        masses(26)
        initial = build("forward12", "src/complete.cpp", "-DORDER", "-DFORWARD", "-lz")
        trace(twelve.files(0)[0], [initial, 26, BASIS, 35000, 0, 1, 12, 12])
    maker = build("starwrite", "src/star12.cpp", "-lz")
    reader = build("starread", "tools/starread.cpp", "-lz")
    folder = WORK / "stars"
    folder.mkdir(exist_ok=True)

    def generate(i, row):
        path = folder / f"{i}.gz"
        trace(path, [maker, 2000000], data=row, keep_rows=False)
        return path

    multiple.verify(reader, generate)


@stage
def dense():
    """All order-26 cases with 13 or more bases, including their geometry."""
    import dense as layers
    masses(26)
    ordinary_readers()
    layers.verify(13, False, ordinary, discard_new=os.environ.get("KS_KEEP_DENSE") != "1")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="Available stages\n" + "\n".join(f"  {name:14} {fn.__doc__}" for name, fn in checks.items()))
    parser.add_argument("stages", nargs="*")
    args = parser.parse_args()
    if any(name not in checks for name in args.stages):
        parser.error("unknown stage, see --help")
    WORK.mkdir(exist_ok=True)
    Path("results/checked").mkdir(parents=True, exist_ok=True)
    for name in args.stages or ["quick"]:
        print("Checking", name, flush=True)
        checks[name]()
        print("Passed", name, flush=True)


if __name__ == "__main__":
    main()
