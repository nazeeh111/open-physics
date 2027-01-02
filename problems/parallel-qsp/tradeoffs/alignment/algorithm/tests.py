"""Independent controls for rounding, dyadic arithmetic and failure handling."""
from fractions import Fraction as Q
from math import gcd, prod
from pathlib import Path
from random import Random

from bounds import Arithmetic, larger
from cutoff import at_least, equality
from cases import CASES
from certify import assess, audit, certify, log_ratio, verify
from endpoint import allocate, deal, direction, regular_column
from packet_io import problem, read, require


def deals(rng):
    for t in range(180):
        k = rng.randrange(2, 13)
        sites = []
        for i in range(10):
            sign = rng.choice([-1, 1])
            sites.append((sign, -sign*Q(rng.randrange(1, 20), 100), i, rng.randrange(1, 50)))
        segments = sites+[(0, Q(0), -1, rng.randrange(15))]
        stats = {"cross": False}
        rows, slots, values = deal(k, sites, segments, stats)
        # Expand occurrences, retaining all common factors in the comparisons.
        items = sorted((sign, h, i) for sign, h, i, count in segments for _ in range(count))
        raw = [[0]*len(sites) for _ in range(k)]
        free, sums = [0]*k, [Q(1)]*k
        for start in range(0, len(items), k):
            part = items[start:start+k]
            part.extend([(0, Q(0), -2)]*(k-len(part)))
            for (sign, h, j), p in zip(sorted(part), sorted(range(k), key=lambda i: (sums[i], i))):
                if j == -1:
                    free[p] += 1
                if j >= 0:
                    raw[p][j] += 1
                    sums[p] *= abs(h)**sign
        require(rows == raw and slots == free and
                len({s/v for s, v in zip(sums, values)}) == 1, "compressed deal mismatch")
    print("Expanded deals", t+1)


def directions(rng):
    for trial in range(100):
        n = rng.choice([5, 31, 1009, 2**39+7])
        cols = []
        for _ in range(5):
            t = Q(rng.randint(25, 100), 100)
            beta = Q(rng.randrange(1, 101), 25)
            sign = rng.choice([-1, 1])
            col = regular_column(t, sign, beta, n)
            v = Q(col[1]+col[2], col[0])
            l, h = log_ratio(1/t, 96)
            require(Q(h, 2**97)-Q(1, n) <= v <= Q(l, 2**97) or (v == 0 and t == 1),
                    "log approximation")
            cols.append(col)
        if trial % 6 == 0:
            cols[4] = cols[0]
        if trial % 10 == 0:
            cols = [cols[0]]*5
        move = direction(cols)
        require(gcd(*move) == 1 and
                all(sum(c*Q(v[i], v[0]) for c, v in zip(move, cols)) == 0 for i in range(4)),
                "pivot residual")
    print("Integer null moves", trial+1)


def powers(rng):
    calc = Arithmetic(29)
    for j in range(240):
        a = rng.randint(1, 2**40)
        e = rng.randint(-40, 3)
        count = rng.randint(1, 82)
        target = (a*Q(2)**e)**count
        lo, hi = [calc.power(a, e, count, up) for up in (False, True)]
        require(lo[0]*Q(2)**lo[1] <= target <= hi[0]*Q(2)**hi[1]
                and not larger(lo, hi), "directed squaring")
    print("Dyadic powers", j+1)


def thresholds(rng):
    for _ in range(90):
        vals = [(Q(rng.randrange(1, 21), 21), rng.randrange(1, 30)) for _ in range(4)]
        shift = rng.randrange(150)
        exact = (1 << shift)*prod(v**c for v, c in vals)
        require(at_least(vals, shift) == (exact >= 1), "product comparison")
        require(equality(vals, shift) == (exact == 1), "equality test")
    n = 10**30
    vals = [(Q(3, 4), n), (Q(1, 3), n)]
    require(not at_least(vals, 2*n-1) and at_least(vals, 2*n)
            and at_least(vals, 2*n+1) and equality(vals, 2*n), "compressed equality")
    for x in (-1, 1):
        vals = [(Q(2**320+x, 2**321), 3)]
        require(at_least(vals, 3) == (x > 0), "precision escalation")
    for count, target in [(46, 0), (47, 6)]:
        data = {"k": 2, "sites": [[-1, 1], [1, 1], [0, count]]}
        rows, stats = allocate(data, adaptive=True)
        require(stats["cut"] == target == audit(data, rows)["cut"], "vote equality")
    for i in range(42):
        k = rng.randrange(2, 7)
        data = {"k": k, "sites": [[0, rng.randrange(30*k, 100*k)]]+
                [[str(Q(j, 15)), rng.randrange(1, 10)] for j in (-15, -13, -2, 1, 6, 14)]}
        sites = [(Q(x), c) for x, c in data["sites"]]
        y = sum(4*c/(1+abs(x)) for x, c in sites)
        expected = 0
        for power in range(6, 15):
            r = y//(1 << power)-k
            if r < 0:
                continue
            cap = Q(1, 1 << (2*power))
            if any(prod(max(((1-abs(x))/(1+abs(x)))**2, cap)**c
                        for x, c in sites if x*side > 0) >= cap**r for side in (-1, 1)):
                expected = power
        rows, stats = allocate(data, adaptive=True)
        require(expected == stats["cut"] == audit(data, rows)["cut"], "wrong scale")
    print("Direct largest-cutoff tests", i+1, "plus compressed and boundary ties")


def tables(rng):
    for k in (2, 5, 8):
        for rest in (0, 1):
            data = {"k": k, "sites": [[0, 16*k+rest]]}
            rows, stats = allocate(data, adaptive=True)
            require(stats["cut"] == 6, "wrong dyadic threshold")
            audit(data, rows, cut=6)
            rows, stats = allocate(data, fixed=True)
            require((stats["path"] == "small") == (rest == 0), "wrong fixed threshold")
            audit(data, rows, cut=-1)
    for trial in range(55):
        k = rng.randrange(2, 12)
        entries = []
        for x in [0, -1, 1, Q(1, 3), Q(-1, 3), Q(1, 3)+Q(1, 10**9),
                  Q(-1, 3)+Q(1, 10**9), 10**80, Q(-7, 9), Q(-8, 9), Q(5, 7)]:
            height = rng.choice([0, 0, Q(1, 10**9), Q(1, 11)])
            entries.append([str(x), str(height), rng.randrange(1, 90)])
        entries.append([0, "1/19", 2**32+trial] if trial % 3 == 0 else [1, 400])
        data = {"k": k, "quadratics": entries}
        for variant in (False, True):
            rows, stats = allocate(data, variant)
            facts = audit(data, rows, variant, stats["cut"])
            require(facts["branch"] == stats["path"], "mode error")
    print("Boundary and adversarial tables", 6+2*(trial+1))


def exact_peaks():
    for n in range(3, 15):
        k = min(4, n)
        h = max(1, n//3)
        b = Q(2*n+3, 3)
        data = {"k": k, "sites": [[-1, h], [str((b-1)/(b+1)), n-h]]}
        rows, _ = allocate(data)
        result, _ = assess(data, rows, 20)

        def maximum(i, j):
            x = b*i/((1+b)*(i+j))
            return max(Q(1), x**i*(b-(1+b)*x)**j)

        value = prod(maximum(i, j) for i, j in rows)/maximum(h, n-h)
        l, u = result["amplitude_millionths"]
        require(l <= 10**6*value <= u, "missed exact peak")
    print("Additional exact continuous ratios", n-2)


def all_scales():
    for name, source in CASES.items():
        data = source()
        k, _, sites = problem(data)
        rows, _ = allocate(data)
        for positive in (True, False):
            cuts = []
            for i, (x, h, _) in enumerate(sites):
                sq = ((1-abs(x))**2+h)/((1+abs(x))**2+h)
                if (x > 0) == positive and 4*sq < 1:
                    cuts.append((sq, i))
            prefix = [0]*k
            for _, i in sorted(cuts):
                prefix = [z+row[i] for z, row in zip(prefix, rows)]
                require(max(prefix)-min(prefix) <= 1, "unbalanced cutoff prefix")
    print("Cyclic prefix checks", len(CASES))


def high_precision():
    data = CASES["purity"]()
    proof = read(Path(__file__).parent/"records"/"purity60.json")
    rows, stats = allocate(data)
    a, b = verify(data, proof)[1]["log_cost"]
    require(proof == certify(data, rows, 60, cut=stats["cut"]), "high precision drift")
    _, _, sites = problem(data)
    c = Q(1, 4)
    derivative = sum(count*(c-x)/((c-x)**2+h)
                     for (x, h, _), count in zip(sites, rows[0]))
    require(derivative != 0 and 0 < a <= b, "false equality at the filter peak")
    print("Purity log K in units of 2^-66", a, b)


def compressed_cli():
    """End-to-end replay with an output grid wider than Python's decimal limit."""
    import json
    import subprocess
    import sys
    import tempfile

    base = Path(__file__).resolve().parent
    flags = [sys.executable, "-BSO", "-X", "int_max_str_digits=640"]
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
        src = Path(tmp)/"one.json"
        dst = Path(tmp)/"allocation.json"
        data = {"k": 2, "sites": [[1, 10**330]]}
        src.write_text(json.dumps(data), encoding="utf-8")
        args = flags+[str(base/"endpoint.py"), str(src), str(dst), "--bits", "4"]
        subprocess.run(args, check=True, capture_output=True)
        subprocess.run(flags+[str(base/"certify.py"), str(src), str(dst)],
                       check=True, capture_output=True)
        original = dst.read_bytes()
        proof = read(dst)
        require(proof["version"] == "ends-5", "expected hexadecimal witnesses")
        require(proof["rows"] == [[5*10**329]]*2, "wrong compressed assignment")
        require(proof["bounds"]["log_cost"][0] == 0, "common endpoint")
        proof["bounds"]["witnesses"][0] = "-0x1"
        try:
            verify(data, proof)
        except ValueError:
            pass
        else:
            raise ArithmeticError("bad compressed witness accepted")
        require(subprocess.run(args, capture_output=True).returncode != 0
                and dst.read_bytes() == original, "existing output was overwritten")
        src.write_text('{"k":2,"sites":[[1,0]]}', encoding="utf-8")
        args[args.index(str(dst))] = str(Path(tmp)/"bad.json")
        require(subprocess.run(args, capture_output=True).returncode != 0
                and not (Path(tmp)/"bad.json").exists(), "failed solve left an output")
    print("Compressed CLI and exclusive output checks passed")


def reject():
    failures = 0
    for i in range(21):
        key = "graded14" if i >= 18 else "paired" if i == 17 else "small"
        data = CASES[key]()
        proof = read(Path(__file__).parent/"records"/(key+".json"))
        rows, fields = proof["rows"], proof["bounds"]
        if i == 0:
            data["sites"][0][0] = 0
        elif i == 1:
            proof["input"] = "wrong"
        elif i == 2:
            proof["bits"] = False
        elif i == 3:
            rows.pop()
        elif i == 4:
            rows[0][0] += 1
        elif i == 5:
            rows[0][0] = True
        elif i == 6:
            rows[1] = rows[1][:-1]
        elif i == 7:
            fields["witnesses"][0] = 10**100
        elif i == 8:
            fields["witnesses"] = [0]*len(fields["witnesses"])
        elif i == 9:
            fields["witnesses"].pop()
        elif i == 10:
            fields["log_cost"][1] -= 1
        elif i == 11:
            fields["log_loss"][0] += 1
        elif i == 12:
            fields["amplitude_millionths"][0] += 1
        elif i == 13:
            proof["extra"] = 0
        elif i == 14:
            proof["version"] = "other"
        elif i == 15:
            proof["aligned"] = 1
        elif i == 16:
            rows[0][0] += 1
            rows[0][1] -= 1
        elif i == 17:
            rows.reverse()
            fields["witnesses"][1:] = reversed(fields["witnesses"][1:])
        else:
            proof["cut"] = [None, -3, 1000000][i-18]
        try:
            verify(data, proof)
        except ValueError:
            failures += 1
        else:
            raise ArithmeticError(f"alteration {i} accepted")
    print("Rejected alterations", failures)


if __name__ == "__main__":
    rng = Random(823203)
    deals(rng)
    directions(rng)
    powers(rng)
    thresholds(rng)
    tables(rng)
    exact_peaks()
    reject()
    all_scales()
    high_precision()
    compressed_cli()
