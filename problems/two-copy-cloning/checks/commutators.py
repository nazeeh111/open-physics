"""Rational input bounds for finite Pauli tests. Python 3.10+, no external packages.

Run with the original three data files in certificate/expanded. This checks
sizes, scales, variations, equations and final scalar comparisons. For the
underlying signed expansion and elimination see certificate/expanded/README.md.
"""
from collections import Counter
from fractions import Fraction as Q
import gzip
import hashlib
import json
from pathlib import Path
import sys
from argparse import ArgumentParser
from contextlib import redirect_stdout
from runpy import run_path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent / "certificate" / "expanded"
SIGNED = run_path(str(HERE / "signed_trial.py"))
INTERVAL = SIGNED["INTERVAL"]
TABLES = SIGNED["T"]
HASHES = {
    "factors": "2ea1064b685eb6e89856f42e2a2cdea6c3de9eb9c846f95ee0f7fb46579cd3d4",
    "debits": "f45fd1c5123a6bd9a0497ddacd52f0925caf38297870bdf6d5fd111fcd6dbe6e",
    "projection": "40e4472afde122445b8d4782b0bb468c1bd70358314196adf9a5b8f42e0666f7",
}
D, K = 10**15, 10**20
TRIAL = Q(22995589536, 10**10)
GATE_COST = 511035731022432163358799372541
INPUT_COST = 38587276798409686860636160000
D0 = 4599117811150727247005869062633302153754892677851235139991296
D1 = 4599117811107059884713008233263318255930420998330539250658432
RESIDUALS = (
    73086705021075689623210451478582712285303539807189504,
    24061898004488611636088234725135424570856866647499776,
    2991159116157440262197629836403946344563991739626880,
    94888989317660535681880559519047798243009627988757248,
    12936817746097168477919518467419293487390819079346176,
)


def read(root, key):
    data = (root / (key + ".json.gz")).read_bytes()
    if hashlib.sha256(data).hexdigest() != HASHES[key]:
        raise ValueError("unexpected input " + key)
    return json.loads(gzip.decompress(data))


def degree(row):
    return len(row[-2]) + len(row[-1])


def size(a, rows, cols, bound):
    assert 0 < len(a) <= rows and 0 < len(a[0]) <= cols
    assert all(len(r) == len(a[0]) and max(map(abs, r)) <= bound for r in a)


def inputs(root):
    base = read(root, "factors")
    de = read(root, "debits")
    p = read(root, "projection")
    assert base["scale"] == p["denominator"] == D and p["units"] == K
    assert p["masses"] == [0, 0] and Q(p["at"], 10**12) == TRIAL
    assert len(base["labels"]) == 640017
    assert max(map(degree, base["labels"])) == 6
    assert len(base["squares"]) == len(de) == 6
    assert len(p["blocks"]) == 3
    for i, ((desc, f), data) in enumerate(zip(base["squares"], de, strict=True)):
        assert max(degree(x) for x, _, _ in desc) <= 3
        size(f, 2400, 2400, D // 200)
        assert len(desc) == len(f) == len(data)
        assert all(abs(x*y) < 10**20 for x, y in data)
        if i < 3:
            u, c = p["blocks"][i]
            size(u, 2400, 34, 16*D)
            size(c, 34, 34, D // 10**5)
            assert len(f) == len(u) and len(u[0]) == len(c)
    assert len(base["centers"]) == 38
    for _, desc, f in base["centers"]:
        assert max(degree(x) for x, _, _ in desc) <= 2
        size(f, 88, 88, D // 20)
    print("Lengths and entry bounds for the ordinary and projected squares verified.")

    cost = increment = 0
    variation = [(g, [], f) for _, g, f in base["variations"]]
    variation.extend((g, z, f) for _, _, g, z, f in base["joint"])
    assert len(variation) == 6
    for g, z, f in variation:
        assert len(g) + len(z) == len(f)
        assert all(len(r[-1]) <= 2 for r in g)
        assert all(degree(r) <= 2 for r in z)
        for col in zip(*f, strict=True):
            cost += sum(map(abs, col))**2
            grouped = Counter()
            for (x, j, _, _), t in zip(z, col[len(g):], strict=True):
                grouped[x, j] += abs(t)
            increment += sum(v*v for v in grouped.values())
    assert (cost, increment) == (GATE_COST, INPUT_COST)
    assert Q(4*cost, D**2) < Q(41, 20)
    assert Q(4*increment, D**2) < Q(155, 1000)
    print("Column and increment costs", cost, increment)

    rates = Counter()
    for equations, den in [(base["equations"], D**2), (p["zeros"], K)]:
        for kind, row, wt in equations:
            assert kind in ("eig", "skew", "rotation")
            label = row[0] if kind == "rotation" else row
            assert degree(label) <= (4 if kind == "eig" else 6)
            rates[kind] += Q(4*abs(wt), den)
    assert rates["skew"] < Q(2, 5) and rates["eig"] < 1 and rates["rotation"] < 1
    assert len(p["eigen"]) == 489
    assert all(degree(row) <= 4 for row, _, _ in p["eigen"])
    slope = 16*sum(abs(wt) for _, _, wt in p["eigen"])
    assert slope == 32523337649474930608 and Q(slope, K) < Q(326, 1000)
    print("Skew coefficient sum", rates["skew"], "one-sided numerator", slope)
    amounts = Counter()
    for (x, y, _, _), _, wt in p["eigen"]:
        amounts[x, y] += 16*abs(wt)
    assert tuple(amounts[r] for r in CLASSES) == H and sum(H) == slope


CLASSES = ((0, 0), (0, 1), (0, 3), (1, 1), (1, 2))
H = (3569663249601372784, 20010185625784369920, 4925052638176379168,
     1482790456990484016, 2535645678922324720)
FIRST = Q(4379, 20000)
RATE = Q(11, 250)
TARGET = 4*Q(
    382617865328385844587979904701411034443993966180735951816201504147,
    665550000000000000000000000000000000000000000000000000000000000000,
)


def price(a, c, values):
    b = Q(1, 2)-a
    weights = (a, (c*a + b/c)/4, a/4, b, b/2)
    return sum(t*w for t, w in zip(values, weights, strict=True))


def bound(a):
    return (D0*a + D1*(Q(1, 2)-a) + price(a, Q(17, 15), RESIDUALS))/D**4


def arithmetic():
    # Bounds for the absolute sums before reduction, with normalized inputs.
    h = 4*(2400*Q(1, 200)**2 + Q(10**20, D**2))
    normal = 6 * 2400**2 * h * (64*(1+34*16))**2
    penalty = 3 * 34 * Q(34*64, 10**5)**2
    centers = 4 * 38 * 88 * Q(88*64, 20)**2
    assert normal + penalty + centers + 10**4 < 10**18
    assert 10**18 * 10**4 < 10**30
    assert D0 > D1 > 0 and 0 < sum(RESIDUALS) < D**4
    assert 2*FIRST < Q(1, 2)
    r = Q(8, 9)
    c = (2*r+Q(1, 2))/(4*r*r-1)
    assert c == Q(369, 350)
    q0 = Q(2299558, 10**6)
    # If a <= FIRST after normalizing a + b = 1/2,
    # the left side minus the right side exceeds 10^(-6).
    assert 2*(q0-1-r)*(Q(1, 2)-FIRST)-c*FIRST > Q(1, 10**6)
    for a in (FIRST, Q(1, 4)):
        assert price(a, Q(1), H) < RATE*K
    w = bound(FIRST)
    assert bound(Q(1, 4)) < w < TRIAL
    assert int((TRIAL-w)*10**21) == 399900582977
    assert (w+RATE*TRIAL)/(1+RATE) == TARGET and TARGET > q0
    print("Bound in probability units", TARGET/4)
    assert Q(57488973830423836614, 10**20) < TARGET/4 < Q(57488973830423836615, 10**20)
    # For either sign of the distance from the trial.
    assert 1-RATE-Q(155, 1000)-Q(10**30, 10**40) > Q(4, 5)
    assert Q(41, 20*4) + Q(2, 5*2) < Q(4, 5)
    assert 4-TARGET < Q(16, 9)
    # Taylor bound, gain, and the change in the inverse square root.
    assert Q(18, 24)/(1-Q(4*2, 30*9)) < 1
    assert Q(1, 9) * (Q(1, 4)-Q(1, 9)) / (1+Q(2, 9)) > Q(1, 80)
    assert Q(1, 16)*(Q(1, 2)-Q(2, 16)) > Q(1, 80)
    assert 1+Q(2, 80) < Q(51, 50)**2
    assert 80*Q(51, 50)*Q(101, 50) < 168
    assert 12*Q(4, 3)/16 <= Q(4, 3)
    assert Q(4, 3)*168 == 224
    # log(2) > 2/3, and 2 log k <= 2k.
    assert 340*Q(2, 3) > 224+2 and Q(2**160, 10**40) > 16
    for k, upper in [(48, Q(575, 1000)), (1000, Q(57489, 100000)),
                     (10**6, Q(5748897383045, 10**13))]:
        assert (TARGET+Q(1, k*k))/4 < upper
        print("At length 2^%d, strictly below %s" % (340*k+160, upper))


def result(targets, logs=None, tables_only=False):
    if not __debug__:
        raise RuntimeError("assertions required")
    assert TABLES["DIAGONAL"] == (D0, D1) and TABLES["PRIMARY"] == RESIDUALS
    assert (TABLES["D"], TABLES["L"], TABLES["K"]) == (D, D, K)
    assert TRIAL == TABLES["Q"] and TABLES["T"] == INPUT_COST
    with redirect_stdout(sys.stderr):
        arithmetic()
        if not tables_only:
            inputs(ROOT)
        earlier = SIGNED["result"]([], logs)
    assert earlier["eigen_cost_by_class"] == list(H)
    lo, hi = map(Q, earlier["strategy_open_interval"])
    assert TARGET/4 < Q(earlier["upper"]) < TARGET/4 + Q(13, 10**13)
    cubic = run_path(str(HERE / "strategies.py"))["cubic"]
    data = INTERVAL["receipt"](lo, hi, TARGET/4, cubic, targets)
    data.update(
        status="commuting bound from differentiated table",
        input_sizes_checked=not tables_only,
        input_sha256=HASHES,
        signed_upper=earlier["upper"],
        mass_floor=str(FIRST),
        residual_price=str(bound(FIRST)),
        slope_bound=str(RATE),
        trial_score=str(TRIAL/4),
        word_bounds=[{"k": k, "length_power_of_two": 340*k+160,
                      "upper": str((TARGET+Q(1, k*k))/4)}
                     for k in (48, 1000, 10**6)],
    )
    return data


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--threshold", action="append", type=INTERVAL["threshold"], default=[])
    parser.add_argument("--tables-only", action="store_true",
                        help="skip the scan over the three compressed input files")
    parser.add_argument("--logs", type=Path, nargs=2, metavar=("PRIMARY", "FINITE"),
                        help="compare printed tables with the two original transcripts")
    parser.add_argument("--json", action="store_true")
    a = parser.parse_args()
    data = result(a.threshold, a.logs, a.tables_only)
    if a.logs:
        print("Both transcripts match the printed totals.", file=sys.stderr)
    if a.json:
        print(json.dumps(data, indent=2, sort_keys=True))
        return
    print(data["status"])
    print("Input sizes checked", data["input_sizes_checked"])
    print("Upper endpoint", data["upper"])
    print("Upper endpoint rounded up", data["upper_rounded_up"])
    print("Gap strictly between", *data["gap_outward_decimal"])
    for row in data["comparisons"]:
        print(row["threshold"], row["value"])


if __name__ == "__main__":
    main()
