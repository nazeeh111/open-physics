#!/usr/bin/env python3
"""Exact finite comparisons in plaquette-screening.tex. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from functools import reduce
from random import Random

rng = Random(276439)
ONE = (1, 0, 0, 0)


def mul(a, b):
    w, x, y, z = a
    s, t, u, v = b
    return (w*s-x*t-y*u-z*v, w*t+x*s+y*v-z*u,
            w*u-x*v+y*s+z*t, w*v+x*u-y*t+z*s)


def conj(a):
    w, x, y, z = a
    return (w, -x, -y, -z)


def unit():
    x, y, z = (rng.randrange(-4, 5) for _ in range(3))
    d = 1 + x*x + y*y + z*z
    q = tuple(F(t, d) for t in (2-d, 2*x, 2*y, 2*z))
    assert mul(q, conj(q)) == ONE
    return q


def prod(path):
    return reduce(mul, path, ONE)


def bianchi():
    # Compare path quotients with the separately based faces and signs.
    walks = [(0,1,2), (1,0,2), (1,2,0), (2,1,0), (2,0,1), (0,2,1)]
    count = 0
    for _ in range(30):
        u = {(x, i): unit() for x in range(8) for i in range(3)
             if not x & (1 << i)}

        def walk(order, x=0):
            q = ONE
            for i in order:
                q = mul(q, u[x, i])
                x += 1 << i
            return q

        def face(i, j, axis, top, sign):
            x = (1 << axis) if top else 0
            h = mul(walk((i,j), x), conj(walk((j,i), x)))
            if sign == -1:
                h = conj(h)
            return prod([u[0,axis], h, conj(u[0,axis])]) if top else h

        faces = [face(0,1,2,False,1), face(0,2,1,True,1),
                 face(1,2,0,False,1), face(0,1,2,True,-1),
                 face(0,2,1,False,-1), face(1,2,0,True,-1)]
        paths = [walk(order) for order in walks]
        assert faces == [mul(a, conj(b)) for a,b in zip(paths, paths[1:]+paths[:1])]
        assert prod(faces) == ONE
        count += 1
    print("signed noncommuting cube products:", count)


def bracket():
    for _ in range(128):
        a = (0, *unit()[1:])
        b = (0, *unit()[1:])
        ab = mul(a,b)
        ba = mul(b,a)
        comm = tuple(x-y for x,y in zip(ab,ba))
        assert comm[0] == 0 and comm[1:] == tuple(2*x for x in ab[1:])
        assert sum(t*s for t,s in zip(a,comm)) == 0
        assert sum(t*s for t,s in zip(b,comm)) == 0
    print("projected products and bracket contractions:", 128)


def hodge():
    # Independent incidences with the boundary at each lower corner.
    n = 3
    vertices = list(product(range(n), repeat=4))
    axes = tuple(range(4))
    sets = {k: [(x,I) for x in vertices for I in combinations(axes,k)]
            for k in range(1,4)}

    def step(x, i, direction=1):
        y = list(x)
        y[i] = (y[i]+direction) % n
        return tuple(y)

    def boundary(x, I):
        for j, i in enumerate(I):
            J = I[:j]+I[j+1:]
            yield 1-2*(j % 2), (step(x,i), J)
            yield 2*(j % 2)-1, (x, J)

    def d(a, k):
        return {(x,I): sum(s*a[y] for s,y in boundary(x,I))
                for x,I in sets[k+1]}

    def adj(a, k):
        ans = dict.fromkeys(sets[k-1],0)
        for x,I in sets[k]:
            for s,y in boundary(x,I):
                ans[y] += s*a[x,I]
        return ans

    b = {key: rng.randint(-20,20) for key in sets[2]}
    curl = d(adj(b,2),1)
    alt = adj(d(b,2),3)
    assert not any(d(curl,2).values())
    assert not any(adj(alt,2).values())
    for x,I in sets[2]:
        lap = 8*b[x,I]-sum(b[step(x,i,t),I] for i in axes for t in (-1,1))
        assert lap == curl[x,I]+alt[x,I]
    print("oriented 4D Hodge identities:", len(b))


def sweep():
    count = 0
    for w, height in product(range(1, 6), repeat=2):
        v = {(x,y):unit() for x in range(w+1) for y in range(height)}
        east = {(x,y):unit() for x in range(w) for y in range(height+1)}

        def walk(steps):
            q = ONE
            x, y = 0, 0
            for step in steps:
                if step == "E":
                    q = mul(q,east[x,y])
                    x += 1
                else:
                    q = mul(q,v[x,y])
                    y += 1
            return q
        sweep_product = ONE
        initial = walk("E"*w+"N"*height)
        previous = initial
        for a in range(height):
            for m in range(w):
                x = w-m-1
                prefix = "N"*a + "E"*x
                d = walk(prefix)
                after = walk(prefix+"NE"+"E"*m+"N"*(height-a-1))
                u = prod([east[x,a], v[x+1,a], conj(east[x,a+1]), conj(v[x,a])])
                transported = prod([d,u,conj(d)])
                assert mul(previous,conj(after)) == transported
                sweep_product = mul(sweep_product,transported)
                assert sweep_product == mul(initial,conj(after))
                previous = after
                count += 1
        assert previous == walk("N"*height+"E"*w)
    print("noncommuting row sweep and partial products:", count)


def path_weights():
    count = 0
    centers = list(product((-8,0,8),repeat=4))
    for corner in product((-5,-2,0,3,4),repeat=4):
        x = [0]*4
        radii = []
        for i, a in enumerate(corner):
            for _ in range(abs(a)):
                if a < 0:
                    x[i] -= 1
                radii.append(sum(map(abs,x)))
                if a > 0:
                    x[i] += 1
        assert tuple(x) == corner
        assert all(r in (j,j+1) for j,r in enumerate(radii))
        for s in {sum(map(abs,y)) for y in centers}:
            assert sum(F(1,(1+abs(r-s))**2) for r in radii) <= 6
            count += 1
    print("tree sums in displaced shells:", count)


def parameters():
    for t in (2,4,16):
        b = F(t**24)
        r = t**6
        delta = F(1,t**9)
        u = r*delta
        lam = F(1,t**9)
        root = F(t**12)
        assert b == root**2 == r**4
        assert delta**2 == r/b
        assert delta*u == 1/root
        assert r**4*delta**4*u**2 == u**6 == lam**2
        assert r**2*delta**2/root == r/b == lam**2
        assert (r**4)*b**(-20) <= b**(-15)
        assert root**(-3)*lam <= root**(-2)*lam**2
        rt = t**4
        assert F(1,rt**3) == rt**3/b == 1/root
        s = b**(-40)
        assert s**4 <= s**3/root**7
        assert s**19 <= (s**3/root**7)**2
        assert t**(21*4) == root**7
    for i,j in product(range(70),repeat=2):
        x, y = F(i,20), F(j,20)
        assert min(x+y,(x+y)**2) <= 2*(x*x+y)
    print("parameter balances:", 3)
    print("rational clipping inequalities:", 70**2)


if __name__ == "__main__":
    bianchi()
    bracket()
    hodge()
    sweep()
    path_weights()
    parameters()
