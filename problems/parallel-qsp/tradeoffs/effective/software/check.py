"""Finite checks of the three-location solver and the effective count split.

Run with python3 -BSO software/check.py. These tests supplement the
analytic estimates. The independent norm brackets use dyadic bisection
of real log derivatives with integer products, with all labeled allocations
enumerated in the indicated small cases.
"""
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random
from subprocess import PIPE, run
from sys import executable

from family import Surd, canonical, grid_value, norm, read_input, solve, upper_index

HERE = Path(__file__).resolve().parent
CASES = HERE.parent / "cases"
PREC = 96
UNIT = 1 << PREC


def check(v, label):
    if not v:
        raise AssertionError(label)


def square_root_box(a, b, d, c):
    """Rational outward bracket of a surd from one integer square root."""
    scale = 1 << 200
    root = isqrt(d*scale**2)
    x = a*scale + b*root
    y = x + b
    return min(x, y), max(x, y), c*scale


def radicals():
    r = Random(504120)
    trials = 0
    for i in range(6000):
        def draw():
            return (r.randint(-100, 100), r.randint(-500, 500),
                    r.randint(0, 50000), r.randint(1, 500))
        a = draw()
        b = draw()
        x = Surd(*a)
        y = Surd(*b)
        lx, ux, dx = square_root_box(*a)
        ly, uy, dy = square_root_box(*b)
        if ux*dy < ly*dx:
            check(x.compare(y) < 0, (a, b))
        elif uy*dx < lx*dy:
            check(x.compare(y) > 0, (a, b))
        else:
            check(x.compare(y) == 0, (a, b))
        f = x.floor_scaled(10**12)
        check(f*dx <= ux*10**12 and (f+1)*dx > lx*10**12, ("floor", a))
        # The two radicands may differ by a nontrivial square.
        h, z, d, c = a
        check(x.compare(Surd(2*h, z, 4*d, 2*c)) == 0, ("tie", a))
        trials += 1
    return trials


def norm_box(h, j, l, B, bits=PREC):
    """Independent dyadic bracket of the full norm of V^h x^j W^l.

    On either half put x=side*u, 0<=u<=1. The log derivative in u
    decreases. Two neighboring dyadic points trap a maximizer.
    Bound a product over this interval using monotonicity of its factors.
    """
    den = 1 << bits
    a = B.numerator+B.denominator
    b = B.numerator-B.denominator
    lower = upper = 0
    for side in (1, -1):
        lo, hi = 0, den
        while hi-lo > 1:
            i = (lo+hi)//2
            derivative = (-side*h*i*(a*den+side*b*i)
                          + j*(den-side*i)*(a*den+side*b*i)
                          + l*side*b*i*(den-side*i))
            if derivative > 0:
                lo = i
            else:
                hi = i
        # Each exact numerator has the same denominator.
        def numerators(i):
            return ((den-side*i)**h, i**j, (a*den+side*b*i)**l)
        u = numerators(lo)
        v = numerators(hi)
        lower = max(lower, u[0]*u[1]*u[2], v[0]*v[1]*v[2])
        upper = max(upper, max(u[0],v[0])*max(u[1],v[1])*max(u[2],v[2]))
    divisor = (2*den)**h * den**j * (2*B.denominator*den)**l
    return lower*UNIT//divisor, (upper*UNIT+divisor-1)//divisor


def comparison_cases():
    total = 0
    for h, j, l in product(range(4), range(8), range(6)):
        for B in (Fraction(111, 110), Fraction(7, 5), Fraction(11, 6)):
            actual, _ = norm(h, j, l, B)
            lo, hi = norm_box(h, j, l, B)
            check(actual.compare(Surd(lo, c=UNIT)) >= 0, ("lower", h, j, l, B))
            check(actual.compare(Surd(hi, c=UNIT)) <= 0, ("upper", h, j, l, B))
            total += 1
    return total


def labeled(k, q, Q, B):
    """Enumerate every count allocation, independently of the penalty formula."""
    r, m = k//2, k*Q
    N = k*q-r-m
    boxes = {(a, j): norm_box(a, j, q-a-j, B)
             for a in range(r+1) for j in range(min(q-a, m)+1)}
    count = 0
    low = high = None

    def visit(left, markers, centers, lo, hi):
        nonlocal count, low, high
        if left == 0:
            if markers == centers == 0:
                low = lo if low is None else min(low, lo)
                high = hi if high is None else min(high, hi)
                count += 1
            return
        for a in range(min(markers, q)+1):
            for j in range(min(centers, q-a)+1):
                if markers-a+centers-j > (left-1)*q:
                    continue
                u, v = boxes[a, j]
                visit(left-1, markers-a, centers-j, lo*u, hi*v)
    visit(k, r, m, 1, 1)
    answer = solve({"k": k, "q": q, "Q": Q, "B": [B.numerator, B.denominator]})
    den = UNIT**k
    factor = 10**answer["decimal_places"]
    floor = answer["ratio_floor"]
    full_low, full_high = norm_box(r, m, N, B)
    check(full_low <= UNIT <= full_high, ("full", k, q, Q))
    check((floor+1)*den > low*factor and high*factor >= floor*den, ("least", k, q, Q))
    # The independently enclosed optimum and the reported assignment agree
    # to 18 decimal places, including when a printed endpoint is exact.
    lower = upper = 1
    for number, a, j, l in answer["groups"]:
        check(a+j+l == q, (a, j, l))
        L, U = boxes[a, j]
        lower *= L**number
        upper *= U**number
    check(upper >= low and lower <= high, ("assignment", k, q, Q))
    check(max(high-low, upper-lower)*10**18 < den, ("precision", k, q, Q))
    return count


def calibrations():
    total = 0
    for k, Q in product((2, 3, 4, 5, 7), (4, 8, 15, 28)):
        q = 4*Q
        r, m = k//2, k*Q
        N = k*q-r-m
        B = grid_value(k, q, Q, 16)
        check(B**N <= Fraction(m, r)**r < (B + Fraction(1, 65536))**N, (k,Q))
        J = upper_index(Q)
        check((J-1)**4 < Q**3 <= J**4, ("index", k, Q))
        values = []
        for j in range(J+2):
            l, h = norm_box(1, j, q-j-1, B)
            v = B**j
            values.append((v*l, v*h))
        result = solve({"k":k, "q":q, "Q":Q, "bits":16})
        j = result["j"]
        check(values[j][0] <= min(u for _,u in values), ("minimum", k, Q))
        check(values[J][0] <= UNIT*B**J <= values[J][1], ("bound", k, Q))
        total += 1
    return total


def prefix_rounding():
    """Check the effective-count propagation for prescribed two-way cuts."""
    r = Random(904)
    total = 0
    for n in range(2, 91):
        data = sorted(r.randint(-40, 40) for _ in range(n))
        weights = [Fraction(1,(1+abs(t))**2) for t in data]
        full = sum(weights)
        for h in range(1, n):
            signs = [(j+1)*h//n-j*h//n for j in range(n)]
            chosen = sum(w for w, s in zip(weights, signs) if s)
            check(sum(signs) == h and abs(chosen - h*full/n) <= 2, ("prefix", n, h))
            total += 1
    return total


def stored_cases():
    seen = 0
    for p in sorted(CASES.glob("*.json")):
        if p.name.endswith("-answer.json"):
            continue
        answer = p.with_name(p.stem+"-answer.json")
        args = [executable, "-BSO", str(HERE/"family.py")]
        a = run(args+["solve", str(p)], stdout=PIPE, stderr=PIPE)
        check(a.returncode == 0 and a.stdout == answer.read_bytes(), p.name)
        v = run(args+["verify", str(p), str(answer)], stdout=PIPE, stderr=PIPE)
        check(v.returncode == 0, p.name)
        v = run(args+["verify", str(p), str(p)], stdout=PIPE, stderr=PIPE)
        check(v.returncode == 2 and not v.stdout, "wrong answer should fail")
        seen += 1
    check(seen > 0, "examples")
    return seen


def large_numbers():
    """Check over-limit output fields and direct reuse of a large rational."""
    n = 1 << 12000
    a = {"k":2, "q":16, "Q":4, "B":[n+1,n]}
    output = solve(a)
    check(output["B"] == [hex(n+1),hex(n)], "encoded B")
    check(solve({**a,"B":output["B"]}) == output, "read encoded B")
    # This case gives a discriminant of over 4300 decimal digits.
    scale = 10**2200
    b = {"k":2, "q":112, "Q":28, "B":[33567*scale+1,32768*scale]}
    result = solve(b)
    check(result["ratio_floor"] == 40159748280 and result["j"] == 1, "index")
    peak = result["peak"]
    check(isinstance(peak["d"], str) and peak["d"].startswith("0x"), "large field")
    check(int(peak["d"],16) > 10**4300 and canonical(result), "serialized result")
    return 2


def invalid_cases():
    bad = [{"k": 2, "q": 16, "Q": 4, "B": [b, d]}
           for b, d in ((0,0), (1,1), (3,2), (5,1), (False,1), (1,-3))]
    for component in ("0x", "0X831f", "0x_831f", "0x0831f", "0x831F", "", "33567"):
        bad.append({"k":2,"q":112,"Q":28,"B":[component,"0x8000"]})
    item = {"k": 4, "q": 64, "Q": 12, "bits": 20}
    for key, value in (("k",1), ("q",2), ("Q",0), ("bits",1),
                       ("k",True), ("bits",False), ("extras",0), ("Q",1.0)):
        bad.append({**item, key: value})
    for data in bad:
        try:
            read_input(data)
        except ValueError:
            continue
        raise AssertionError(("invalid", data))
    return len(bad)


def groups():
    """Exercise prescribed totals to all leaves of the degree tree."""
    count = 0
    for b in (4, 5, 7, 12, 30):
        for k in range(b, 165):
            whole = k//b
            a = [(i+1)*k//whole - i*k//whole for i in range(whole)]
            for n in sorted(set((k, k+1, 2*k-1, 2*k, 3*k+5, 10**20+k%11))):
                p = n//k
                def visit(a, D):
                    check(p*sum(a) <= D <= (p+1)*sum(a), ("integral", n, k, b))
                    if len(a) == 1:
                        check(b <= a[0] <= 2*b, ("leaf", n, k, b))
                        return D
                    i = len(a)//2
                    left, right = a[:i], a[i:]
                    if sum(left) > sum(right):
                        left, right = right, left
                    X = (sum(left)*D + sum(a)-1)//sum(a)
                    check(D <= 4*X <= 3*D, ("cut", n, k, b))
                    return visit(left, X)+visit(right, D-X)
                check(visit(a, n) == n, ("total", n, k, b))
                count += 1
    return count


def terminal():
    """Terminal containment for huge lists stored as three multiplicities.

    For (1-x)^m (1+x/R)^a (1-x/R)^z the log in u=1-x is concave.
    An inward derivative below zero at u=2r proves localization.
    Test the full list and the two prescribed children.
    """
    total = 0
    for R in (10**6, 10**9, 10**15):
        for m in (1, 3, 7, 23):
            a, z = 2*R**2+3, R**2+5
            n = a+m+z
            M = 1+Fraction(m, 4)+Fraction(a+z, (R+1)**2)
            L = Fraction(a-z, R)
            r = 4000*M/L
            check(0 < r < Fraction(1, 4), ("window", R, m))
            for h in ((n+3)//4, n//3, n//2, (3*n)//4):
                x = h*a//n
                y = h*(a+m)//n-x
                w = h-x-y
                parts = [(a, m, z), (x,y,w), (a-x,m-y,z-w)]
                for A, H, Z in parts:
                    slope = Fraction(A-Z,R)
                    mass = 1+Fraction(H,4)+Fraction(A+Z, (R+1)**2)
                    share = Fraction(A+H+Z, n)
                    check(abs(slope-share*L) <= 2, ("slope", R, m, h))
                    check(mass <= share*M+3, ("mass", R, m, h))
                    check(slope >= L/8, ("direction", R, m, h))
                    derivative = H/(2*r)-A/(R+1-2*r)+Z/(R-1+2*r)
                    check(derivative < 0, ("maximum", R, m, h))
                    total += 1
    return total


if __name__ == "__main__":
    print("Radical comparisons, floors and ties", radicals(), flush=True)
    print("Independent interval-norm brackets", comparison_cases(), flush=True)
    allocations = sum(labeled(k, q, Q, grid_value(k, q, Q, 16))
                      for k,q,Q in ((2,16,4),(3,16,4),(4,16,4),(2,112,28)))
    print("Labeled allocations enumerated", allocations, flush=True)
    print("Full grid and index searches", calibrations(), flush=True)
    print("Prescribed count cuts", prefix_rounding(), flush=True)
    print("Degree trees", groups(), flush=True)
    print("Terminal derivative comparisons", terminal(), flush=True)
    print("Rejected invalid inputs", invalid_cases(), flush=True)
    print("Large-number input and output checks", large_numbers(), flush=True)
    print("Stored solve and verification cases", stored_cases(), flush=True)
