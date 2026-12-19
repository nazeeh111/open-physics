"""Two rational weight pairs for the three Pauli measurements.

Integer arithmetic verifies positivity of the two-variable Hessian
after the direction of the point has been minimized. A second check
compares both polynomials at D+1 rational arguments.
"""
from fractions import Fraction as Q
from math import comb


P = (114064, 1202984, 1922874, 572519, 16384)
Q0 = (40320, 725760, 1905120, 1058400, 99225)
PAIRS = ((76, 77, 23, 27, 30, 44), (24, 25, 323, 359, 25, 42))


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def add(a, b, k=1):
    return [(a[i] if i < len(a) else 0) + k*(b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def prod(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def polynomials(a, m, b, n):
    left = prod([0, m-a], add(prod([n], P), Q0, -b))
    right = prod([0, n-b], add(prod([m], P), Q0, -a))
    shift = prod([1, -1], add(prod([a*n+b*m], Q0),
                             prod([m*n, a*n+b*m-m*n], P), -1))
    h = add(add(left, right), shift, -1)
    g = add(prod(prod([4], left), right), prod(h, h), -1)
    return h, g


def evalp(c, x):
    return sum(z*x**k for k, z in enumerate(c))


def expand(c, l, r):
    d = len(c)-1
    out = [0]*(d+1)
    for k, z in enumerate(c):
        for j in range(k+1):
            for i in range(d-k+1):
                out[i+j] += z*100**(d-k)*comb(k, j)*l**(k-j)*r**j*comb(d-k, i)
    return out


def blocks():
    for idx, (a, m, b, n, h, k) in enumerate(PAIRS):
        hp, gp = polynomials(a, m, b, n)
        for l, r, c in ((0, h, hp), (h, k, gp), (k, 50, gp), (50, 75, gp), (75, 100, hp)):
            v = expand(c, l, r)
            yield idx, l, r, c, v


def hessian_check():
    count = 0
    for idx, l, r, c, v in blocks():
        a, m, b, n, _, _ = PAIRS[idx]
        d = len(c)-1
        A, B = Q(a, m), Q(b, n)
        require(len(v) == d+1 and min(v) > 0, (idx, l, r, v))
        for j in range(d+1):
            y = Q(j, d)
            s = 1-y
            pl, ql = evalp(P, y), evalp(Q0, y)
            alpha = ql/pl
            first, second = y*(1-A)*(1-B*alpha), y*(1-B)*(1-A*alpha)
            h = first + second - s*((A+B)*(alpha-y)-s)
            w = h*m*n*pl if d == 6 else (4*first*second-h*h)*(m*n*pl)**2
            require(w == evalp(c, y), "polynomial formula")
            require(sum(z*(100*y-l)**i*(r-100*y)**(d-i) for i, z in enumerate(v))
                    == (100*(r-l))**d*w, "expansion")
        count += d+1
        print(idx+1, l, r, d, min(v))
    require(count == 106, count)
    print(count, "positive coefficients, 106 identity checks")


def constants():
    for idx, (a, m, b, n, _, _) in enumerate(PAIRS):
        A, B = Q(a, m), Q(b, n)
        x, z = [(Q(69, 73), Q(4, 27)), (Q(16, 21), Q(15, 31))][idx]
        require(0 < z <= x < 1 and x+z-2*x*z/3 == 1, "qutrit weights")
        u, v, w = (A+x)/2, (B+z-1)/2, B/2
        print("Bound in bits", u, v, w)
        if not idx:
            require(u == Q(10861, 11242) and v == 0 and w == Q(23, 54),
                    "relative estimate")
            require(u+w*Q(2, 25) > 1, "third axis")
        else:
            require(v > 0 and u+v*Q(29, 40) > 1, "crossed estimate")
            print("Exact threshold", (1-u)/v)


if __name__ == '__main__':
    hessian_check()
    constants()
