"""Six-variable certificate for the crossing of two different optimal controls.

All numerical strings in the contact box are exact decimal rationals. The
root is defined by its equations and box. No approximate optimizer is used
by the verification.
"""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from math import comb, factorial, lcm

base = run_path(str(Path(__file__).with_name("paired.py")))
check = base["check"]
split = base["split"]
children = base["children"]


def prepare():
    return [{(a, b, c, j): v for j, p in enumerate(group)
             for (a, b, c), v in p.v.items()} for group in base["polynomial_data"]()]


leading, det = prepare()


def derivative(p, axis):
    out = {}
    for key, v in p.items():
        d = list(key)
        j = d[axis]
        if j:
            d[axis] -= 1
            out[tuple(d)] = v*j
    return out


def eval_at(p, pt, absolute=False):
    # Evaluate over one common denominator.
    lim = [max(t[j] for t in p) for j in range(4)]
    powers = [[x.numerator**k*x.denominator**(m-k) for k in range(m+1)]
              for x, m in zip(pt, lim)]
    den = 1
    for x, m in zip(pt, lim):
        den *= x.denominator**m
    u, v, w, z = powers
    return Q(sum((abs(t) if absolute else t)*u[i]*v[j]*w[k]*z[l]
                 for (i, j, k, l), t in p.items()), den)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mul(a, b):
    return [[dot(row, col) for col in zip(*b)] for row in a]


def inverse(m):
    n = len(m)
    g = [row[:] + [Q(int(i == j)) for j in range(n)] for i, row in enumerate(m)]
    for i in range(n):
        j = max(range(i, n), key=lambda k: abs(g[k][i]))
        g[i], g[j] = g[j], g[i]
        den = g[i][i]
        check(den, "contact Jacobian is singular")
        v = [x/den for x in g[i]]
        for k in range(n):
            if k != i and g[k][i]:
                g[k] = [a-g[k][i]*b for a, b in zip(g[k], v)]
        g[i] = v
    r = [a[n:] for a in g]
    check(mul(m, r) == [[int(i == j) for j in range(n)] for i in range(n)], "inversion")
    return r


def equations(center, radius):
    rows = []
    value, jac, error = [], [], []
    for x in (0, 2):
        axes = [x, x+1, 4, 5]
        point = [center[i] for i in axes]
        outer = [u+radius for u in point]
        check(min(point) > radius, "positive box")

        def variation(p):
            return sum(eval_at(derivative(p, k), outer, True) for k in range(4))

        for p in (det, derivative(det, 0), derivative(det, 1)):
            row, delta = [Q(0)]*6, [Q(0)]*6
            value.append(eval_at(p, point))
            for k, i in enumerate(axes):
                t = derivative(p, k)
                row[i] = eval_at(t, point)
                delta[i] = variation(t)
            jac.append(row)
            error.append(delta)
        rows.append((axes, point, x))
    return value, jac, error, rows


center = [Q(n, 10**42) for n in (
    1002411978978323382568556770273354809293700,
    205265042017956284536426321961186970349498,
    1583323864498403792319868412376960267424418,
    1879151099327691988297200433293813694330128,
    1557006222481797656166463499161029095421716,
    1587854456115766235382165459965551698146539)]
tiny, large = Q(1, 10**30), Q(1, 10**6)


def certify():
    f, jac, error, info = equations(center, large)
    inv = inverse(jac)
    norm = max(map(sum, mul([[abs(x) for x in row] for row in inv], error)))
    check(tiny*norm < Q(1, 100), "Jacobian contraction")
    check(max(abs(dot(row, f)) for row in inv) < tiny/10, "residual")
    for i, (_, _, k) in enumerate(info):
        a, b, c = 3*i, 3*i+1, 3*i+2
        d = jac[b][k]-large*error[b][k]
        e = jac[c][k+1]-large*error[c][k+1]
        z = abs(jac[b][k+1])+large*error[b][k+1]
        check(min(d, e) > 0 and d*e > z*z, "positive Hessian")
        num, den = -jac[a][4], jac[a][5]
        check(min(num-tiny*error[a][4], den-tiny*error[a][5]) > 0, "positive gradient")
        lo = (num-tiny*error[a][4])/(den+tiny*error[a][5])
        hi = (num+tiny*error[a][4])/(den-tiny*error[a][5])
        x = (52228, 52834)[i]
        check(Q(x, 10**6) < lo <= hi < Q(x+1, 10**6), "slope")
    y, cap = center[-2:]
    def endpoint(y, cap):
        return (y+6)/(2*(y+11+8*cap/y))
    # s+4=y+6 and 8+s+e=y+11+8*cap/y.
    p0 = endpoint(y-tiny, cap+tiny)
    p1 = endpoint(y+tiny, cap-tiny)
    low = (y+6-tiny)*(Q(1, 2)-p1)/4
    high = (y+6+tiny)*(Q(1, 2)-p0)/4
    check(Q("0.18239974566950679701") < p0 <= p1 < Q("0.18239974566950679702"),
          "weight enclosure")
    check(Q("0.60002677455933465935") < low <= high < Q("0.60002677455933465936"),
          "score enclosure")
    check(cap-tiny > 2*(y+2+tiny)/(y+3+tiny) and
          cap-tiny > (7*(y+tiny)+24)/(4*(y+tiny+4)), "above both references")
    print("Two stationary gates in one contracting box. Strict Hessians and distinct slopes.")


def lower_grids():
    # Bound the Bernstein coefficients uniformly on the contact intervals.
    # Use all parameter monomials after homogenizing the two spatial variables.
    for _, terms in base["data"]():
        x, y = center[-2:]
        lo = []
        for i, j, m in terms:
            start = (x-tiny)**j*(y-tiny)**i
            end = (x+tiny)**j*(y+tiny)**i
            if not lo:
                lo = [[Q(0)]*len(row) for row in m]
            for dst, src in zip(lo, m):
                for k, z in enumerate(src):
                    dst[k] += z*(start if z > 0 else end)
        den = lcm(*(z.denominator for row in lo for z in row))
        yield [[int(z*den) for z in row] for row in lo]


def inside(i, j, k):
    n = 1 << k
    if j+1 == n:
        return None
    for pos in (0, 2):
        r, h = center[pos:pos+2]
        if (r-large < 3*Q(i, n)-1 < 3*Q(i+1, n)-1 < r+large and
            h-large < Q(j, n-j) < Q(j+1, n-j-1) < h+large):
            return pos//2
    return None


def contact_boxes():
    totals = [0, 0, 0, 0]
    def visit(a, b, i, j, depth):
        totals[3] = max(totals[3], depth)
        if all(min(row) > 0 for row in a):
            if all(min(row) > 0 for row in b):
                totals[0] += 1
                return
            which = inside(i, j, depth)
            if which is not None:
                totals[1+which] += 1
                return
        check(depth < 35, "unverified cell")
        for t, (p, q) in enumerate(zip(children(a), children(b))):
            visit(p, q, 2*i+t//2, 2*j+t%2, depth+1)
    a, b = lower_grids()
    visit(a, b, 0, 0, 0)
    check(min(totals) > 0, "both contact neighborhoods used")
    print("Strict cells, two exceptions, maximum depth", totals)


if __name__ == "__main__":
    certify()
    contact_boxes()
