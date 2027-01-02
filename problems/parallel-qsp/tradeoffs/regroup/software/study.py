"""Reproduce the certificates and test the arithmetic against exhaustive controls."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, comb, floor, gcd, prod
from pathlib import Path

from packet_io import read, require
from plan import mix, plan
from solve import ordered, solve
from verify import dynamic, verify


HERE = Path(__file__).resolve().parent.parent / "cases"


def gaussian():
    """Public purity filter. Carry the independent uniform error calculation."""
    c = Q(1, 4)
    width = (1+c)**2
    gamma = remainder = Q(0)
    sites = []
    for j in range(128):
        radius = 4+Q(j, 128)
        h = (Q(3, 5)*radius)**2 if j % 2 else Q(0)
        for offset in (-radius, radius):
            sites.append([str(c+offset), str(h)])
        sigma = 1/(radius**2+h)**2
        rate = 2*(radius**2-h)*sigma
        require(0 <= sigma*width <= rate and rate*width < 1, "Gaussian shape")
        gamma += rate
        remainder += max(sigma, rate**2/(2*(1-rate*width)))
    lam = gamma-remainder*width
    require(lam > 0 and Q(9, 16)*remainder/lam**2+abs(gamma-Q(86371, 10000))*width
            <= Q(2193, 500000), "uniform Gaussian approximation")
    return {"interval": ["-1", "1"], "packets": [sites[i::32] for i in range(32)]}


def fixtures():
    x, y, w = ["0", "0"], ["5/6", "0"], ["3/5", "0"]
    cluster = {"interval": ["0", "1"], "packets": [[x, x], [x, y], [y, y], [y, y]]}
    endpoint = {"interval": ["0", "1"], "packets": [[x, w]]*16+[[w, w]]*16}
    mixed = {"interval": ["-1/2", "3/2"], "packets": [
        [["-1", "0"], ["-3/4", "1/6"]], [["-1", "2"], ["-2", "0"]],
        [["2", "1/3"], ["3", "0"]], [["3/2", "0"], ["5", "1/9"]],
        [["-1/2", "0"], ["1/4", "1/7"]]]}
    cyclic = gaussian()
    yield "cluster", cluster, cluster, Q(1, 10000)
    yield "spread", plan(cluster), cluster, Q(1, 10000)
    yield "mixed", mixed, mixed, Q(1, 1000)
    yield "endpoint", endpoint, endpoint, Q(1, 10**6)
    yield "mirror", plan(cyclic), cyclic, Q(1, 10**6)
    yield "cyclic", cyclic, cyclic, Q(1, 1000)


def pairings(items):
    if not items:
        yield ()
    for i in range(1, len(items)):
        for rest in pairings(items[1:i]+items[i+1:]):
            yield ((items[0], items[i]),)+rest


def peak(h, t):
    """Squared norm of x^h (6x-5)^t on [0,1] at its two candidate maxima."""
    c = Q(5*h, 6*(h+t))
    return max(Q(1), (c**h * (5-6*c)**t)**2)


def exhaustive(results):
    profiles = {}
    seen = tests = 0
    for rows in pairings(tuple(range(8))):
        counts = tuple(sum(i < 3 for i in packet) for packet in rows)
        values = []
        for p in (1, 2):
            best = Q(0)
            for subset in combinations(range(4), p):
                h = sum(counts[i] for i in subset)
                t = 2*p-h
                best = max(best, peak(h, t)*peak(3-h, 5-t)/peak(3, 5))
                tests += 1
            values.append(best)
        name = "cluster" if max(counts) == 2 else "spread"
        require(profiles.setdefault(name, values) == values, "asymmetric counts")
        require(all(l <= value <= u for (l, u), value in zip(results[name], values)),
                "continuous optimum outside certificate")
        seen += 1
    require(seen == 105 and tests == 1050 and
            all(x < y for x, y in zip(profiles["spread"], profiles["cluster"])),
            "pairing optimum mismatch")
    print("Exact pairings", seen, "split tests", tests)
    for name, pair in sorted(profiles.items()):
        print(name, *pair)


def arithmetic():
    runs = 0
    for d, alphabet in [(3, 3), (4, 2), (5, 2)]:
        for row in product(range(alphabet), repeat=2*d):
            a, b = row[:d], row[d:]
            exact = [max(prod(a[i] if i in chosen else b[i] for i in range(d))
                         for chosen in combinations(range(d), p))
                     for p in range(1, d//2+1)]
            vals, ix = ordered((a, 1), (b, 1))
            require(vals == exact == dynamic(a, b), "cardinality prices disagree")
            require(all(prod(a[i] if i in ix[:p] else b[i] for i in range(d)) == val
                        for p, val in enumerate(exact, 1)), "bad witness order")
            runs += 1
    print("Zero and tie controls", runs)

    # All 28 degree-six count rows on three sites, initially distinct.
    rows = [[i, j, 6-i-j] for i in range(7) for j in range(7-i)]
    initial = list(map(sum, zip(*rows)))
    result = mix(rows)
    support = set(map(tuple, result))
    require(list(map(sum, zip(*result))) == initial and
            all(sum(row) == 6 and min(row) >= 0 for row in result) and
            len(support) <= 4 and
            all(gcd(*(x-y for x, y in zip(a, b))) == 1
                for a, b in combinations(support, 2)), "compression failure")
    print("Three-site profiles", 28, "after mixing", len(support))


def reject():
    problem0, proof0 = read(HERE/"cluster.json"), read(HERE/"cluster.proof.json")
    failures = 0
    for i in range(14):
        obj = deepcopy(problem0)
        proof = deepcopy(proof0)
        requested = Q(1, 10000)
        original = None
        if i == 0:
            obj["packets"][0][0][0] = "1/9"
        elif i in (1, 2):
            proof["trees"][i-1] = proof["trees"][i-1][:-1]
        elif i == 3:
            proof["trees"][0] += "."
        elif i == 4:
            proof["trees"][1] = "."
        elif i == 5:
            proof["witnesses"][0] = "0"
        elif i == 6:
            proof["witnesses"][1][0] = "-1"
        elif i == 7:
            proof["witnesses"][2][2] = [1, 1]
        elif i == 8:
            proof["witnesses"][1][2] = [True]
        elif i == 9:
            proof["squared_costs"][0] = ["1", "1"]
        elif i == 10:
            proof["squared_costs"][0] = ["1000", "1000"]
        elif i == 11:
            requested = Q(1, 100000)
        elif i == 12:
            original = read(HERE/"mixed.json")
        else:
            proof["trees"][0] = "."
        try:
            verify(obj, proof, requested, original)
        except ValueError:
            failures += 1
    require(failures == 14, "accepted negative control")
    print("Corruptions and overclaims rejected", failures)


def display(q, up):
    # Outward rounding to six significant digits, all reported costs >= 1.
    power = len(str(floor(q)))-1
    unit = Q(10)**(power-5)
    digits = (ceil if up else floor)(q/unit)
    if digits == 1000000:
        digits, power = 100000, power+1
    return f"{digits//100000}.{digits%100000:05d}e{power}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--match", action="store_true", help="also regenerate proofs")
    args = parser.parse_args()
    results = {}
    for name, data, source, rel in fixtures():
        require(read(HERE/(name+".json")) == data, "fixture mismatch")
        proof = read(HERE/(name+".proof.json"))
        if args.match:
            require(proof == solve(data, rel), "record drift")
        vals = verify(data, proof, rel, source)
        results[name] = vals
        print(name, "cells", *(t.count(".") for t in proof["trees"]))
        for p in sorted({1, len(vals)}):
            lo, hi = vals[p-1]
            print(p, display(lo, False), display(hi, True))
    require(all(lo == hi == Q(3, 2)**(4*p)
                for p, (lo, hi) in enumerate(results["endpoint"], 1)), "endpoint costs")
    require(results["mirror"] == [(1, 1)]*16 and
            all(lo > 1 for lo, _ in results["cyclic"]), "filter comparison")
    print("Middle split choices", comb(32, 16))
    # The ideal range estimate uses log 40 < 3.689, certified by a partial sum.
    term = total = Q(1)
    for i in range(1, 30):
        term *= Q(3689, 1000*i)
        total += term
    require(total > 40, "log bound")
    for name in ("mirror", "cyclic"):
        upper = max(hi for _, hi in results[name])
        trials = ceil(2*Q(3689, 1000)*upper**2/(Q(1, 40)-Q(2193, 500000))**2)
        print(name, "sufficient trials", trials)
    exhaustive(results)
    arithmetic()
    reject()


if __name__ == "__main__":
    main()
