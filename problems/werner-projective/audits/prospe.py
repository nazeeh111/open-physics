"""Optional cross-checks for the Prospe Labs order-three estimate.
Run with an upstream source directory at the revision in README.md.
The finite witness is self-contained and does not use these tables.
"""

import csv
import json
import os
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Keep Python assertions enabled.")
parser = ArgumentParser(description=__doc__)
parser.add_argument("repository", type=Path)
base = parser.parse_args().repository
expected = {
    "checks/kg3-enclosure-3.csv": "3e836885285e6b4247df65b07017320884b262cac91b1df642c2c66331cd4236",
    "checks/kg3-enclosure-4-ball-arithmetic.json": "9bab1dbf1053a75666b3729351ff50c7bd2d11715f26918daae8831ce8281fda",
    "model/J8b.json": "ccd79c7c8585c061d3f9c5efc1b0b9ea6efb5ab8c915db80895e3a07575bbb95",
    "results/bound-601.json": "178bc594f05b64219914571fd847f42c7a4d0da4a797dbe22a6ca7bd706db79c",
    "results/c-1201.csv": "a92c994099d7c81b7cd66d027a3cdc35e940d05505e478d9ada5b0f9d13b0dd4",
    "results/mu-601.json": "f52deee956b83e5bfe87dab1d77e19194767abaf8720b090edb385517d081cb6",
    "results/second-enclosure.json": "f5daf7e284541de5268e7282a91384f3a36c41fc31b9b0c747b68a605e162fd9",
}
files = {}
for key, h in expected.items():
    path = base / key
    assert sha256(path.read_bytes()).hexdigest() == h, path
    files[path.name] = path


def read(name):
    return json.loads(files[name].read_bytes())


def rows(name):
    return list(csv.reader(files[name].read_text().splitlines()))[1:]


print("Seven pinned input files match.", flush=True)
# The first CSV gives round-trippable binary64 values as its specification.
# Convert to the exact rational of each such number before doing arithmetic.
terms = {}
for k, c, e in rows("c-1201.csv"):
    x, y = F(float(c)), F(float(e))
    terms[int(k)] = [(x - y, x + y)]
b = read("second-enclosure.json")
for k, x, y in b["coeff"]:
    terms[k].append((F(x, 1 << b["bits"]), F(y, 1 << b["bits"])))
for f in [rows("kg3-enclosure-3.csv"), read("kg3-enclosure-4-ball-arithmetic.json")]:
    for k, x, y in f:
        terms[int(k)].append((F(x), F(y)))
mu = read("mu-601.json")
t = F(int(mu["t_lo"]), 1 << mu["scale_bits"])
assert mu["mprime"] == 601 and len(terms) == 601
for k in range(1, 1202, 2):
    box = terms[k]
    assert len(box) == 4 and max(x for x, y in box) <= min(y for x, y in box), k


def bound(j):
    total = 0
    for k in range(3, 1202, 2):
        a, b = [F(int(v), 1 << mu["scale_bits"]) for v in mu["mu"][str(k)]]
        assert a <= b and max(abs(a), abs(b)) <= 1 + F(1, 10**30)
        total += max(map(abs, terms[k][j])) * max(abs(a), abs(b))
    return (1 + total * F(1000, 561)) / (t * terms[1][j][0])


# Machin upper bound on pi for the sinh estimate.
def angle(x, n):
    return sum(F((-1) ** i, (2 * i + 1) * x ** (2 * i + 1)) for i in range(n))


assert 16 * angle(5, 13) - 4 * angle(239, 12) < F(31415927, 10**7)
q = F(31415927, 10**7) * F(561, 2000)
assert sum(q**i / factorial(i) for i in range(1, 24, 2)) + 2 * q**25 / factorial(25) < 1
for j in range(4):
    w = bound(j)
    z = -(-w * 10**16 // 1)
    if not j:
        assert F(z, 10**16) == F(read("bound-601.json")["K_upper"])
    assert w > F(1445117453523, 10**12) > F(250, 173)
    print("Order-three enclosure", j + 1, "ceiling times 10^16", z)
print("Checked all 601 interval intersections and all four quotients.")
# Direct projection against the three Cartesian coordinates.
m = read("J8b.json")
assert m["ms"] == list(range(3, 162, 2)) and len(m["pares"]) == 31
T = 1 << 60


def trans(q):
    x = F(q) * T
    assert x.denominator == 1
    return x.numerator


text = []
weights = []
for p in m["pares"]:
    weights.append(F(p["peso"]))
    for side in ["alice", "bob"]:
        xs = p[side + "_a"]
        ys = p[side + "_b"]
        assert len(xs) == len(ys) == 80
        nums = [trans(v) for a, b in zip(xs, ys) for v in [a, b]]
        assert sum(map(abs, nums)) < T
        text.extend(nums)
assert sum(weights) == 1 and all(0 < w < 1 for w in weights)
with TemporaryDirectory(prefix="werner-prior-") as d:
    exe = Path(d) / "first"
    code = Path(__file__).resolve().with_name("first.cpp")
    run(
        [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-ftrapv", code, "-o", exe],
        check=True,
    )
    p = run(
        [exe],
        input=" ".join(map(str, text)) + "\n",
        capture_output=True,
        text=True,
        check=True,
    )
V = [[F(int(x), 4 * T) for x in line.split()] for line in p.stdout.splitlines()]
assert len(V) == 62 and all(len(v) == 3 and all(abs(x) <= 1 for x in v) for v in V)
# A coefficient error in one term costs <= 2/j times that in its predecessor
# since 2q has Laurent norm below 2. Both real and imaginary quotients truncate.
err = step = F(0)
for j in range(1, 25):
    step = 2 * step / j + F(2, T)
    err += step
err = (err + F(2**25, factorial(25))) / 4
v = sum(
    3 * w * sum(a * b for a, b in zip(V[2 * i], V[2 * i + 1]))
    for i, w in enumerate(weights)
)
diff = 9 * (2 * err + err * err)
lo, hi = v - diff, v + diff
print("c1 lies between", lo * 10**17 // 1, -((-hi * 10**17) // 1), "in units of 1e-17")
assert (
    F(69198302540806860, 10**17) < lo <= hi < F(69198302540806913, 10**17) < F(173, 250)
)
x, y = rows("c-1201.csv")[0][1:]
a, b = F(float(x)), F(float(y))
assert a - b < lo < hi < a + b
print("strictly inside published enclosure and < 173/250 without any subsequent costs")
