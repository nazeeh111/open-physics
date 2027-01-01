"""Suggest a short integer vector. Every suggestion is tested exactly in gates.py.

Only the search uses Decimal. A rejected guess, repeated eigenvalue or failed
division never yields a verdict about the game.
"""
from decimal import Decimal as D, localcontext


def dot(x, y):
    return sum((a*b for a, b in zip(x, y)), D(0))


def tridiagonal(a):
    """Symmetric Householder reduction. Retain the factors to undo the basis change."""
    d, b, reflectors = [], [], []
    while len(a) > 1:
        d.append(a[0][0])
        v = a[0][1:]
        a = [row[1:] for row in a[1:]]
        beta = dot(v, v).sqrt()
        if v[0] > 0:
            beta = -beta
        b.append(beta)
        if not beta:
            reflectors.append(None)
            continue
        v[0] -= beta
        norm = dot(v, v).sqrt()
        u = [z/norm for z in v]
        t = [2*dot(row, u) for row in a]
        c = dot(t, u)
        w = [x-c*y for x, y in zip(t, u)]
        for i, row in enumerate(a):
            for j in range(i+1):
                a[j][i] = row[j] = row[j]-w[i]*u[j]-u[i]*w[j]
        reflectors.append(u)
    return d+[a[0][0]], b, reflectors


def pivots(d, b, shift):
    p = [shift-d[0]]
    for x, y in zip(d[1:], b):
        if p[-1] <= 0:
            break
        p.append((shift-x)-y*y/p[-1])
    return p


def direction(d, b, digits):
    # Make shift I - A strictly positive before computing a column of its inverse.
    low, high = D(0), D(1)
    for _ in range(4*(digits+12)):
        middle = (low+high)/2
        if pivots(d, b, middle)[-1] > 0:
            high = middle
        else:
            low = middle
    shift = high+D(10)**(-digits-9)
    left = pivots(d, b, shift)
    right = pivots(d[::-1], b[::-1], shift)[::-1]
    if len(left) != len(d) or min(left+right) <= 0 or len(right) != len(d):
        raise ArithmeticError("inconclusive shift")
    # The smallest Schur complement gives the largest diagonal of the inverse.
    k = min(range(len(d)), key=lambda i: left[i]+right[i]+d[i]-shift)
    v = [D(1)]*len(d)
    for i in range(k-1, -1, -1):
        v[i] = b[i]*v[i+1]/left[i]
    for i in range(k+1, len(d)):
        v[i] = b[i-1]*v[i-1]/right[i]
    return v


def estimate(matrix, denominator, rates, digits):
    with localcontext() as ctx:
        ctx.prec = digits+30
        roots = [D(r).sqrt() for r in rates]
        a = [[D(x)*t/(denominator*s) for x, t in zip(row, roots)]
             for row, s in zip(matrix, roots)]
        d, b, reflectors = tridiagonal(a)
        v = direction(d, b, digits)
        for i in range(len(reflectors)-1, -1, -1):
            h = reflectors[i]
            if h is not None:
                z = 2*dot(h, v[i+1:])
                v[i+1:] = [x-z*y for x, y in zip(v[i+1:], h)]
        v = [x*r for x, r in zip(v, roots)]
        scale = D(10)**(digits+6)/max(map(abs, v))
        return [round(x*scale) for x in v]
