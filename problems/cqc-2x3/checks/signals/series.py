"""Exact noncommuting Taylor data in X Z order, with i**y taken out."""

from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial


def power(n):
    # n times nth homogeneous term of log(2 alpha)
    # plus n times the two likelihood logarithms
    ans = defaultdict(int)
    for d in range(n // 2 + 1):
        for e in range(n // 2 + 1 - d):
            h = n // 2 - d - e
            c = comb(n // 2, d) * comb(n // 2 - d, e) * (-1) ** e
            if n % 2:
                for i in range(3):
                    ans[2 * d + (i == 0), 2 * e + (i == 1), 2 * h + (i == 2), ""] += c
            else:
                ans[2 * d, 2 * e, 2 * h, ""] -= c
    for i in range(1, n + 1):
        v = (-1) ** (n + 1) * comb(n, i)
        ans[n - i, 0, 0, "a" * i] += v
        ans[0, 0, n - i, "b" * i] += v
    return ans


def bit(k):
    x, y, z, w = k
    return (x + y + w.count("a")) % 2, (z + y + w.count("b")) % 2


def trace(degree):
    """Qubit trace of exp(H), normalized, omitting the constant.
    T[k] holds k! times degree k of the current power H**j.
    Output numerators accumulate with denominator (k!)**2.
    """
    bare = [{}] + [power(i) for i in range(1, degree + 1)]
    H = [
        [(x, y, z, w, c, bit((x, y, z, w))[0]) for (x, y, z, w), c in s.items()]
        for s in bare
    ]
    out = [{} for _ in range(degree + 1)]
    T = [{(0, 0, 0, ""): 1}] + [{} for _ in range(degree)]
    for j in range(1, degree + 1):
        V = [defaultdict(int) for _ in range(degree + 1)]
        for k in range(j - 1, degree):
            for (x, y, z, w), n in T[k].items():
                if not n:
                    continue
                e = (y + z + w.count("b")) % 2
                for l in range(1, degree + 1 - k):
                    R = V[k + l]
                    f = n * (factorial(k + l) // factorial(k) // l)
                    for a, b, c, v, m, h in H[l]:
                        R[x + a, y + b, z + c, w + v] += (-1 if e and h else 1) * m * f
        T = V
        for k in range(j, degree + 1):
            R = out[k]
            for m, n in T[k].items():
                if n and not any(bit(m)):
                    R[m] = R.get(m, 0) + n * (factorial(k) // factorial(j))
    return [
        {m: F(n, factorial(k) ** 2) for m, n in R.items() if n}
        for k, R in enumerate(out)
    ]


def classify(r):
    counts = defaultdict(F)
    for (x, y, z, w), v in r.items():
        a = w.count("a")
        b = len(w) - a
        if len(w) < 2:
            tag = "0"
        elif y >= 2:
            tag = "Y"
        elif y == 1 and min(a, b) < 2:
            if not a or not b:
                raise AssertionError(w)
            tag = "i"
        elif not a or not b:
            tag = "P"
        elif max(a, b) == 1:
            tag = "D"
        elif min(a, b) == 1:
            tag = "N"
        else:
            tag = "M"
        counts[tag] += abs(v)
    return counts


def require(test, what):
    if not test:
        raise ValueError(what)


def low(series):
    """Determine degrees one through four from the predicted operator expression."""
    require(not series[1] and not series[2], "linear and quadratic")
    goal = defaultdict(F)
    # Terms from -(J**2 + 2xz(A o B))/6, followed by the y**2 terms.
    J = [(0, 1, "a", 1), (1, 0, "b", 1), (0, 0, "ab", F(1, 2)), (0, 0, "ba", F(1, 2))]
    for x, z, w, h in J:
        for m, n, v, k in J:
            goal[x + m, 0, z + n, w + v] -= F(h * k, 6)
    for w in ["ab", "ba"]:
        goal[1, 0, 1, w] -= F(1, 6)
    for w in ["aa", "bb"]:
        goal[0, 2, 0, w] += F(1, 6)  # i**2 taken out
    require(series[4] == goal, "quartic")
    for r in series:
        for (x, y, z, w), v in r.items():
            swap = w.translate(str.maketrans("ab", "ba"))
            require(r.get((z, y, x, swap)) == (-1) ** y * v, "basis exchange")
            require(r.get((x, y, z, w[::-1])) == (-1) ** y * v, "reversal")


def pd6(r):
    # actual even terms in 1-Z, y=0
    target = {
        (2, 0, 2, "aa"): 544,
        (1, 0, 2, "aaa"): 256,
        (0, 0, 2, "aaaa"): 64,
        (4, 0, 0, "bb"): 64,
        (3, 0, 1, "ab"): 416,
        (3, 0, 1, "ba"): 416,
    }
    target.update(
        {
            (z, 0, x, w.translate(str.maketrans("ab", "ba"))): n
            for (x, y, z, w), n in target.items()
        }
    )
    val = {
        k: -1440 * v
        for k, v in r.items()
        if not k[1] and (not "a" in k[3] or not "b" in k[3] or len(k[3]) == 2)
    }
    require(val == target, "pure or bilinear degree six")
    for u in range(2):
        for v in range(2):
            L = 480 + 288 * u + 64 * v
            R = 480 + 64 * u + 288 * v
            c = 416 * (u + v)
            require(L * R >= c * c, "degree-six determinant")


def run():
    t = F(1, 10)
    r = trace(13)
    low(r)
    pd6(r[6])
    require(r[3] == {(0, 1, 0, "ab"): F(-1, 6), (0, 1, 0, "ba"): F(1, 6)}, "cubic term")
    # bounds per variable of R,W,S,Y and mixed products RW,RS,WS
    R = W = S = Y = RW = RS = WS = F(0)
    q = F(708, 1000)
    require(F(1733, 1000) ** 2 > 3, "sqrt3")
    require(q * q > F(1, 2), "sqrt2")
    for n in range(5, 14):
        c = classify(r[n])
        b = t ** (n - 4)
        require(not c["0"], "unmatched word")
        print(
            n,
            len(r[n]),
            *[str(c[s]) for s in ["P", "D", "N", "M", "Y", "i"]],
            flush=True,
        )
        R += b * (F(1, 3) if n == 6 else (c["P"] + c["D"]) / 2)
        W += b * c["M"]
        S += b * (c["M"] * (t * (n - 2) / 2) ** 2 + c["i"] * (n - 2) * t * q / 2)
        Y += b * (c["Y"] + c["i"] * (n - 2) * t * q / 2)
        RW += b * q * c["N"]
        RS += b * q * c["N"] * (n - 4) * t
        WS += b * c["M"] * (n - 2) * t
    tail = (
        t**10
        * 2**14
        * 120
        * (1 + (6 * t) ** 2)
        / (1 - 2 * t * F(17, 15) * F(13, 12) ** 2)
    )
    print("tail", tail, float(tail))
    print("coef", *[float(s) for s in [R, W, S, Y, RW, RS, WS]])
    # Outward upper bounds in millionths for simpler reproduction in the text.
    upper = [3610, 11305, 14373, 37092, 18826, 3884, 4657, 365]
    inputs = [R, W, S, Y, RW, RS, WS, tail]
    require(all(v <= F(c, 10**6) for v, c in zip(inputs, upper)), "coefficient bound")
    R, W, S, Y, RW, RS, WS, tail = [F(c, 10**6) for c in upper]
    m = (1 - F(1733, 1000) * t) * ((1 - 2 * t) / (1 - t)) ** 2
    for gain in [F(1, 10000)]:
        r0 = F(1, 54) - tail - R - gain
        w0 = F(1, 54) - tail - W - gain
        s0 = m / 4 - F(8, 6) * t * t - F(1, 9) - tail - S - gain
        y0 = F(1, 24) - tail - Y - gain
        print("diagonals", *[float(s) for s in [r0, w0, s0, y0]], flush=True)
        det2 = r0 * w0 - (RW / 2) ** 2
        det3 = s0 * det2 - (r0 * WS**2 + w0 * RS**2 + RW * RS * WS) / 4
        print("determinants", float(det2), float(det3), flush=True)
        require(min(r0, w0, s0, y0, det2, det3) > 0, "matrix margin")
    print("verified")


if __name__ == "__main__":
    run()
