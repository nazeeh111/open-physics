"""Exact rational certificates for two three-site polynomials.

Run with python3 -BSO software/certificate.py. All printed intervals are
outward. The actual inputs have the rational roots given below.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt

# q, ordered root numerators over 10^20, proposed minimizer.
CASES = (
    (10**4, (143303070385123751, 658455567539989978, 51656835610881230292), 100),
    (10**8, (1392964274143418, 6395620723531364, 50027957291398389458), 9999),
)
SCALE = 10**45
TERMS = 48


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def log_unit(p, d):
    """Lower and upper integers for SCALE times log(p/d), 1 <= p/d <= 2."""
    require(d <= p <= 2*d, "log-unit range")
    u, v = p-d, p+d
    a, b = u, v
    lo = 0
    for j in range(TERMS):
        lo += (2*SCALE*a) // (b*(2*j+1))
        a *= u*u
        b *= v*v
    # y=(p-d)/(p+d)<=1/3. Remainder <= 3 y^(2*TERMS+1).
    rem = (3*SCALE*a+b-1) // b
    return lo, lo+TERMS+rem


LN2 = log_unit(2, 1)


@lru_cache(None)
def log_bounds(x):
    """Bounds in SCALE units for a positive rational argument at most one."""
    require(0 < x <= 1, "log argument")
    p, d = x.numerator, x.denominator
    e = d.bit_length()-p.bit_length()
    if (p << e) < d:
        e += 1
    l, h = log_unit(p << e, d)
    return l-e*LN2[1], h-e*LN2[0]


def add(*xy):
    return sum(x for x, _ in xy), sum(y for _, y in xy)


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def display(x):
    factor = 10**10
    l = x[0]*factor//SCALE
    h = -((-x[1]*factor)//SCALE)
    require(0 <= h-l <= 2, "outward interval width")
    return f"[{l}, {h}] / 10^10"


def lognorm(sites, powers):
    """Enclose log ||prod(x-site)^power|| on [0,1]."""
    terms = [(z, n) for z, n in zip(sites, powers) if n]
    require(all(0 < z < 1 and n > 0 for z, n in terms), "support")

    def bracket(a, b):
        lo = hi = 0
        for z, n in terms:
            require(z < a or b < z, "root in extremum bracket")
            s, t = sorted((abs(a-z), abs(b-z)))
            lo += n*log_bounds(s)[0]
            hi += n*log_bounds(t)[1]
        return lo, hi

    candidates = [bracket(Q(e),Q(e)) for e in (0,1)]
    for (a, _), (b, _) in zip(terms,terms[1:]):
        for _ in range(128):
            x = (a+b)/2
            slope = sum(n/(x-z) for z, n in terms)
            if slope > 0:
                a=x
            elif slope < 0:
                b=x
            else:
                a=b=x
                break
        candidates.append(bracket(a,b))
    return max(l for l,_ in candidates), max(h for _,h in candidates)


def certify(q, numerators, witness):
    m = 3*isqrt(q)
    N = 3*q-1-m
    sites = tuple(Q(i,10**20) for i in numerators)
    require(0 < sites[0] < sites[1] < sites[2] < 1, "ordered sites")
    require(m+1 <= q and N > 0, "load range")
    full = lognorm(sites, (m,1,N))

    @lru_cache(None)
    def column(v, b):
        return lognorm(sites, (v,b,q-v-b))

    @lru_cache(None)
    def loss(u):
        require(0 <= u <= m, "admissible split")
        v = (m-u)//2
        w = m-u-v
        return sub(add(column(u,1),column(v,0),column(w,0)),full)

    # lognorm is convex on the integer line for each fixed marker count.
    # The balanced unmarked pair repeats each successive difference twice.
    # Thus a strict comparison with the two neighbors certifies a global min.
    opt=loss(witness)
    for i in (-1,1):
        require(loss(witness+i)[0] > opt[1], "strict neighbors")
    tolls = [sub(loss(m//3+i),opt) if m//3+i != witness else (0,0)
             for i in range(-3,4)]
    print("q",q,"counts",m,1,N,"optimal marker-column count",witness)
    print("log K",display(opt))
    for delta,x in zip(range(-3,4),tolls):
        print("delta",delta,"excess",display(x))
    print("distinct column norms",column.cache_info().currsize)
    return opt,tolls


if __name__ == "__main__":
    for case in CASES:
        certify(*case)
