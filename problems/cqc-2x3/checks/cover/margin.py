"""A quantitative supporting-plane margin and an upper bound on the tail weights."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from domain import M, interval, need, sweep
from grams import read_file


def certify(x, z, eta):
    a, b = x - 2*eta, z - 2*eta
    s = a*a + b*b
    need(0 < a < b and s < 1, "shifted corner")
    # H(sqrt(s)) is increasing. Round the root down.
    scale = 1 << 96
    r = F(isqrt(s.numerator * scale**2 // s.denominator), scale)
    need(0 < r and r*r <= s, "lower root")
    H = interval(r)[0]/r
    D = (interval(b)[1] - interval(a)[0])/(b-a)
    return H > D and eta*((1-1/H)/s - F(1,2)) >= F(2,10**14)


def support(plan):
    counts = Counter()
    for low, high, edge, method in plan:
        if method == "diagonal":
            continue
        x, z = F(edge,M), F(low,M)
        need(F(1,200) < x < z and x*x+z*z < 1, "support corner")
        for j in range(8,12):
            if certify(x, z, F(1,10**j)):
                counts[j] += 1
                break
        else:
            raise ValueError(("no quantitative margin", edge, low))
    need(sum(counts.values()) == 129, "support count")
    print("Quantitative supporting margins at 129 corners", dict(sorted(counts.items())))


def weight_bounds(group):
    # Upper bounds on theta after scaling, beta and xi. The spectral
    # factor on the second index is at most one on both branches.
    n = len(group["atoms"])
    coeff = []
    for name in group["atoms"]:
        terms = read_file(HERE/"grams"/(name+".gz"))
        need(terms["id"] == name and len(terms["coefficients"]) == 23, "tail identity")
        coeff.append(max(F(0), F(terms["coefficients"][-1], terms["common"])))
    den = 10**11
    for (_, right, _, top), vertices in group["rectangles"]:
        x, z = F(right,M), F(top,M)
        need(len(vertices)==4 and all(len(v)==3*n+24 for v in vertices), "tail data")
        need(all(v[3*j+2]>=0 for v in vertices for j in range(n)), "moment weight")
        theta = max(sum(coeff[j]*v[3*j+2] for j in range(n)) for v in vertices)/den
        beta = F(max(v[3*n+2] for v in vertices),den)
        xi = F(max(v[3*n+1] for v in vertices),den)
        need(min(theta,beta,xi)>=0, "tail coefficient")
        h = F(3,2)*(theta*(1+2*x/3+x*x) + F(3,2)*beta*(1+x)**2*(1+z)**2 + x*x*xi)
        need(h <= F(1,5), "tail weight")
        yield h


def main():
    boxes, weights = [], []
    for path in sorted((HERE/"tiles").glob("*.gz")):
        group = read_file(path)
        boxes.extend(tuple(b) for b,v in group["rectangles"])
        if group["kind"] == "T":
            weights.extend(weight_bounds(group))
    need(len(weights)==280, "tail count")
    print("280 reverse-only weights at most 1/5")
    support(sweep(boxes))


if __name__ == "__main__":
    main()
