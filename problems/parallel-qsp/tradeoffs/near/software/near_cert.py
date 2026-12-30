"""Certify exact three-peak examples of the vanishing-cost problem.

The Newton proposals do not enter any proof. Dyadic enclosures certify
existence and uniqueness of the two parameters and bound every competing
factorization, including those using extra slots.
"""

from argparse import ArgumentParser
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as Q
from json import dumps, loads
from math import isqrt
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def ceil(a, b):
    return -(-a // b)


def series(a, b):
    """Enclose 2 atanh(a/b), with 0 <= a/b <= 1/3."""
    check(0 <= 3 * a <= b and b > 0, "logarithm series domain")
    u, v = a * S // b, ceil(a * S, b)
    lo = hi = 0
    x, y = u * u // S, ceil(v * v, S)
    j = 1
    while v > 2:
        lo += u // j
        hi += ceil(v, j)
        u, v = u * x // S, ceil(v * y, S)
        j += 2
    # Remainder at most 2z^j/(1-z^2) < 3z^j.
    return 2 * lo, 2 * hi + 3 * v


def log_of(x):
    """Scaled enclosure of log(x/S) for a positive integer x."""
    check(x > 0, "nonpositive log argument")
    bit = x.bit_length() - 1
    shift = bit - BITS
    h = 1 << bit
    l, u = series(x - h, x + h)
    return l + min(shift * L.a, shift * L.b), u + max(shift * L.a, shift * L.b)


def box(x):
    if type(x) is int:
        return I(S * x, S * x)
    if type(x) is I:
        return x
    raise TypeError(type(x))


class I:
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        check(type(a) is type(b) is int and a <= b, "invalid enclosure")
        self.a, self.b = a, b

    def __add__(self, other):
        y = box(other)
        return I(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if type(other) is int:
            a, b = self.a * other, self.b * other
            return I(min(a, b), max(a, b))
        y = box(other)
        p = (self.a * y.a, self.a * y.b, self.b * y.a, self.b * y.b)
        return I(min(p) // S, ceil(max(p), S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is int and other > 0:
            return I(self.a // other, ceil(self.b, other))
        y = box(other)
        if y.b < 0:
            return (-self) / (-y)
        check(y.a > 0, "division by possible zero")
        a = self.a * S // (y.a if self.a < 0 else y.b)
        b = ceil(self.b * S, y.b if self.b < 0 else y.a)
        return I(a, b)

    def __rtruediv__(self, other):
        return box(other) / self

    def __lt__(self, other):
        return self.b < box(other).a

    def __gt__(self, other):
        return self.a > box(other).b

    def __abs__(self):
        if self.a >= 0:
            return self
        if self.b <= 0:
            return -self
        return I(0, max(self.b, -self.a))

    def sqrt(self):
        return I(isqrt(self.a * S), isqrt(self.b * S) + 1)

    def log(self):
        lo, hi = log_of(self.a)
        return I(lo, hi if self.a == self.b else log_of(self.b)[1])


def largest(items):
    return I(max(x.a for x in items), max(x.b for x in items))


def integer(x):
    a, b = x.a // S, x.b // S
    check(a == b, "integer boundary")
    return a


def decimal_bounds(x, digits=11):
    h = 10**digits
    l = x.a * h // S
    r = ceil(x.b * h, S)
    check(0 <= l <= r <= l + 2, "insufficient displayed accuracy")
    return f"[{l // h}.{l % h:0{digits}d},{r // h}.{r % h:0{digits}d}]"


def phase(n):
    """Integer square root solution of n/(a+3j)+j = T+2/3."""
    a = isqrt(3 * n - 1) + 1
    t = n // a + 1
    c = a - 3 * t - 2
    j = (isqrt(c * c + 4 * ((3 * t + 2) * a - 3 * n)) - c) // 6

    def err(j):
        return Q(n, a + 3 * j) + j - Q(3 * t + 2, 3)

    check(j >= 0 and err(j) <= 0 <= err(j + 1), "phase bracket")
    return a + 3 * min((j, j + 1), key=lambda i: abs(err(i)))


def proposals(N, M, precision):
    """Supply approximations only. The later interval signs are decisive."""
    with localcontext() as ctx:
        ctx.prec = precision
        r = D(M) / N
        u = D("0.28")
        a = (N + M + 1) * r
        for _ in range(13):
            b = M + 1 + (N + 1) * r * u
            c = (b * b - 4 * a * u).sqrt()
            e = 2 * u / (b + c)
            i = (b + c) / (2 * a)
            gap = (
                N * ((1 - r * e) / (1 - r * i)).ln()
                + M * ((u - e) / (i - u)).ln()
                + (e / i).ln()
            )
            grad = M / (u - e) + M / (i - u)
            u -= gap / grad
        b = D(0)
        val = N * (1 - r * e).ln() + M * (u - e).ln() + e.ln()
        for _ in range(10):
            v = (1 - b) * r
            gap = N * ((1 - b) / (1 + b)).ln() + M * (v / (2 - v * u)).ln() + (v / 2).ln() + val
            b -= gap / (-2 * N / (1 - b * b) - (M + 1) / (1 - b) - M * r * u / (2 - v * u))
        return u, b


def stationary(A, B, u, rho):
    # Multiplicities A,B,1. Divide the smaller root via the product
    # identity to avoid subtracting two nearly equal intervals.
    h = (A + B + 1) * rho
    v = B + 1 + (A + 1) * rho * u
    d = (v * v - 4 * h * u).sqrt()
    e, i = 2 * u / (v + d), (v + d) / (2 * h)
    check(0 < e < u < i < 1 / rho, "stationary points")
    return e, i


def endpoints_record(x):
    return [x.a, x.b]


def interval(data):
    check(type(data) is list and len(data) == 2, "interval endpoints")
    return I(*data)


def tied(N, M, source=None):
    rho = box(M) / N

    def band(x, k):
        a, d = x.as_integer_ratio()
        y = (a * S) // d
        v = k << (BITS - 2 * N.bit_length() - 92)
        return I(y - v, y + v)

    def endpoints(a):
        return I(a.a, a.a), I(a.b, a.b)

    if source is None:
        u0, b0 = proposals(N, M, 3 * len(str(N)) + 88)
        u = band(u0, 1)
        b = band(b0, 8)
    else:
        u = interval(source["xi"])
        b = interval(source["b"])
    check(box(1) / 10 < u < box(1) / 2 and -box(1) / 2 < b < 0, "root domains")

    def left(u, e):
        return N * (1 - rho * e).log() + M * (u - e).log() + e.log()

    def gap(u):
        e, i = stationary(N, M, u, rho)
        return left(u, e) - N * (1 - rho * i).log() - M * (i - u).log() - i.log()

    ul, ur = endpoints(u)
    check(gap(ul) < 0 < gap(ur), "equal interior heights")
    e, i = stationary(N, M, u, rho)
    h = left(u, e)

    def tilt(x):
        v = (1 - x) * rho
        return N * ((1 - x) / (1 + x)).log() + M * (v / (2 - v * u)).log() + (v / 2).log() + h

    bl, br = endpoints(b)
    check(tilt(bl) > 0 > tilt(br), "equal endpoint height")
    r = (1 - b) * rho
    z = 1 - r * u
    check(-1 < b < 0 < z < 1, "three ordered sites")

    def charges(t):
        return ((1 + z) / (r * abs(t - u))).log(), (2 / (r * t)).log()

    return b, z, r, u, charges(e), charges(i)


def minimum(n, M, deficit, source=None):
    """Enclose the unrestricted optimum at the implicit exact sites."""
    N = n - M - 1
    b, z, r, u, (A, B), (C, D) = tied(N, M, source)
    h = ((1 - b) / (1 + b)).log()
    rho = box(M) / N
    q = n - deficit
    U = M * A + B
    V = M * C + D
    gap = (C * B - A * D) / U
    pivot = ((1 + z) / (1 - z)).log() / h
    check(pivot < box(N) / (M + 1), "continuous switch precedes mean")
    check(U > V > 0 and gap > 0, "supporting gap")

    def probe(s, j):
        x = U * s / N - A * j
        y = V * s / N - C * j
        return largest((abs(x), abs(y), abs(x - y)))

    def cost(s, j):
        # Normalize both factors by their modulus at the full maximum -1.
        check(0 < s < N and 0 < j < M, "two nondegenerate products")
        Ue = s * h + j * ((1 - z) / (1 + z)).log()
        t = (z - b) / (s + j)
        Ui = s * (s * t / (1 + b)).log() + j * (j * t / (1 + z)).log()
        first = largest((box(0), Ue))
        check(Ui < first, "independent two-root endpoint test")

        def height(t):
            return (
                (N - s) * (h + (1 - rho * t).log())
                + (M - j) * (r * abs(t - u) / (1 + z)).log()
                + (r * t / 2).log()
            )

        e, i = stationary(N - s, M - j, u, rho)
        second = largest((box(0), height(e), height(i)))
        return first + second

    # Removing only copies at b leaves -1 optimal for the other factor.
    # Its exact best cost occurs at the smallest admissible number.
    check(0 < deficit <= min(q, N), "degree cap")
    best = deficit * h
    chosen = deficit, 0
    probe_low = probe(deficit, 0)
    tried = 1
    j = 1
    while j <= M and not j * gap > best:
        check(j < 100, "too many minority classes")
        lo = max(0, deficit - j)
        t = integer(N * j * A / U)
        for s in {min(N, max(lo, t)), min(N, max(lo, t + 1))}:
            val = probe(s, j)
            if val < probe_low:
                probe_low = val
            else:
                check(val > probe_low, "unresolved probe order")
        # The exact ratio at fixed j decreases and then increases
        # with a switch at pivot*j. See README for the proof.
        t = integer(pivot * j)
        for s in {min(N, max(lo, t)), min(N, max(lo, t + 1))}:
            if probe(s, j) > best:
                continue
            val = cost(s, j)
            tried += 1
            check(val.b >= probe(s, j).a, "probe comparison")
            if val < best:
                best = val
                chosen = s, j
            else:
                check(val > best, "unresolved cost order")
        j += 1
    check(j > M or (j * gap > best and j * gap > probe_low), "unbounded tail")
    check(probe_low.a <= best.b and best.a > 0, "positive cost")
    s, j = chosen
    check(deficit <= s + j <= q, "two-slot realization")
    return probe_low, best, s, j, tried, b, z, u


def balanced(n, r, logn, lam, source):
    """Certify a near integer mass for the self-consistent scale."""
    if r == 1:
        return phase(n) - 1, logn / (2 * box(n).sqrt()), logn / 2
    if source is None:
        with localcontext() as ctx:
            ctx.prec = len(str(n)) + 110
            width = D(n).ln()
            target = -(D(r) * width / n).ln()
            t = target / 2
            for _ in range(10):
                t -= (2 * t - t.ln() + (1 - t / width).ln() - target) / (
                    2 - 1 / t - 1 / (width - t)
                )
            M = round(t.exp())
        a, b = t.as_integer_ratio()
        c = (a * S) // b
        rad = 1 << (BITS - n.bit_length() - 130)
        value = I(c - rad, c + rad)
    else:
        M = source["m"]
        check(type(M) is int and 1 < M < n - 1, "minority count")
        value = interval(source["u"])

    def balance(u):
        return 2 * u - u.log() + (1 - u / logn).log() - lam

    check(
        1 < value < logn / 2
        and balance(I(value.a, value.a)) < 0 < balance(I(value.b, value.b)),
        "balanced root",
    )
    check(box(M - 1).log() < value < box(M + 1).log(), "nearest mass")
    return M, (box(r) / n * value * (logn - value)).sqrt(), value


def case(e, r, tag, refined=False, source=None):
    global S, BITS, L
    n = 10**e
    BITS = 3 * n.bit_length() + 210
    S = 1 << BITS
    L = I(*series(1, 3))
    logn = box(n).log()
    if tag == "fixed":
        M = 50
        r = integer(n * box(M).log() / (4 * (M + 1) ** 2 * logn) + box(1) / 2)
    d = r * logn / n
    lam = -d.log()
    xi = (box(r) / n * (logn - lam / 2) * (lam / 2)).sqrt()
    if tag != "fixed":
        M = phase(n) - 1 if r == 1 else integer((n * lam / (r * (2 * logn - lam))).sqrt())
    bound = 2 * xi / box(3).sqrt() if r == 1 else xi
    root = None
    if tag == "fixed":
        bound = d
    elif refined:
        M, xi, root = balanced(n, r, logn, lam, source)
        bound = 2 * xi / box(3).sqrt() if r == 1 else xi
    probe, actual, s, j, tried, b, z, parameter = minimum(n, M, r, source)
    if tag == "fixed":
        check(probe > 48 * d, "fixed-M separation")
    return dict(
        n=n,
        q=n - r,
        m=M,
        N=n - M - 1,
        r=r,
        method="fixed" if tag == "fixed" else "balanced" if refined else "explicit",
        scale_bits=BITS,
        u=endpoints_record(root) if root else None,
        b=endpoints_record(b),
        z=endpoints_record(z),
        xi=endpoints_record(parameter),
        split=[[s, j, 0], [n - M - 1 - s, M - j, 1]],
        probed_cost=endpoints_record(probe),
        optimal_cost=endpoints_record(actual),
        tried=tried,
        scale=endpoints_record(bound),
        normalized_probe=decimal_bounds(probe / bound),
        normalized_optimum=decimal_bounds(actual / bound),
    )


def main():
    cli = ArgumentParser(description=__doc__)
    choices = cli.add_mutually_exclusive_group()
    choices.add_argument("--all", action="store_true", help="print all 26 normalized examples")
    choices.add_argument(
        "--json", action="store_true", help="generate all 26 exact certificates"
    )
    choices.add_argument(
        "--check", action="store_true", help="check cases/ties.json without Newton proposals"
    )
    opt = cli.parse_args()
    full = opt.all or opt.json or opt.check
    jobs = []
    for e in (12, 24, 48, 72) if full else (12, 72):
        jobs.extend(((e, 1, "one"), (e, 2, "two"), (e, 10 ** (e // 2), "sqrt")))
    if full:
        jobs.extend(((16, None, "fixed"), (36, None, "fixed")))
        jobs.extend(
            ((72, 5, "slow"), (72, 166, "log"), (72, 10**60, "fast"), (72, 10**65, "faster"))
        )
    plan = [(*job, False) for job in jobs]
    if full:
        jobs = [
            (12, 2, "two"),
            (24, 10**12, "sqrt"),
            (72, 1, "one"),
            (72, 2, "two"),
            (72, 10**36, "sqrt"),
            (72, 5 * 10**23, "integer"),
            (72, 10**60, "fast"),
            (72, 10**65, "faster"),
        ]
        plan.extend((*job, True) for job in jobs)
    if opt.check:
        fixed = (Path(__file__).resolve().parent.parent / "cases" / "ties.json").read_text(
            encoding="utf8"
        )
        records = loads(fixed)
        check(type(records) is list and len(records) == len(plan), "wrong case count")
    else:
        fixed = ""
        records = [None] * len(plan)
    done = []
    for job, record in zip(plan, records, strict=True):
        e, _, tag, refined = job
        if opt.check:
            check(type(record) is dict, "case document")
        c = case(*job, source=record)
        done.append(c)
        if not opt.json and not opt.check:
            r = c["r"]
            rtag = r if r < 100000 else tag
            print(
                f"{c['method']} n=10^{e:02d} deficit={rtag} j={c['split'][0][1]} rows={c['tried']}",
                c["normalized_probe"],
                c["normalized_optimum"],
            )
    packed = dumps(done, indent=2, sort_keys=True) + "\n"
    if opt.json:
        print(packed, end="")
        return
    if opt.check:
        check(packed == fixed, "certificate differs from the recomputed bounds")
    print(len(done), "implicit exact ties, global optima certified for every k>=2.")


if __name__ == "__main__":
    main()
