#!/usr/bin/env python3
"""Exact algebra checks for the finite-shift comparison.
Python standard library only, exact integer and rational arithmetic.
No project file is read. The limit argument itself needs a proof.
"""
from fractions import Fraction as R
from itertools import combinations, product
from math import prod
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
rng = Random(10121926)


class Mat:
    def __init__(self, rows):
        self.rows = [list(row) for row in rows]
        self.m, self.n = len(self.rows), len(self.rows[0])
        assert all(len(row) == self.n for row in self.rows)

    def __getitem__(self, i):
        return self.rows[i]

    def __eq__(self, other):
        return self.rows == other.rows

    def __add__(self, b):
        assert (self.m, self.n) == (b.m, b.n)
        return mat(self.m, self.n, lambda i, j: self[i][j]+b[i][j])

    def __sub__(self, b):
        return self+(-1)*b

    def __rmul__(self, c):
        return mat(self.m, self.n, lambda i, j: c*self[i][j])

    def __matmul__(self, b):
        assert self.n == b.m
        result = [[0]*b.n for _ in range(self.m)]
        for i, row in enumerate(self.rows):
            for k, x in enumerate(row):
                if not x:
                    continue
                for j, y in enumerate(b[k]):
                    if y:
                        result[i][j] += x*y
        return Mat(result)

    @property
    def t(self):
        return Mat(zip(*self.rows))

    def norm2(self):
        return sum(x*x for row in self.rows for x in row)

    def trace(self):
        assert self.m == self.n
        return sum(self[i][i] for i in range(self.n))


def mat(m, n, f):
    return Mat([[f(i, j) for j in range(n)] for i in range(m)])


def identity(m, n=None):
    return mat(m, n or m, lambda i, j: int(i == j))


def zero(m, n):
    return mat(m, n, lambda i, j: 0)


def stack(a, b):
    return Mat(a.rows+b.rows)


def plus(terms):
    terms = iter(terms)
    return sum(terms, next(terms))


def diagonal(ds):
    return mat(len(ds), len(ds), lambda i, j: ds[i] if i == j else 0)


def orth(n):
    result = identity(n)
    for _ in range(2):
        v = Mat([[rng.randint(1, 6)] for _ in range(n)])
        result = result@(identity(n)-R(2, v.norm2())*(v@v.t))
    assert result.t@result == identity(n)
    return result


def iso(n, d):
    return orth(n)@identity(n, d)


def coordinates(m):
    t = identity(m, 2*m)
    d = mat(2*m, 2*m, lambda i, j: int((i+m) % (2*m) == j))
    return t, t.t@t, d


def ip(x, y):
    return sum(a*b for r, s in zip(x.rows, y.rows, strict=True)
               for a, b in zip(r, s, strict=True))


def params(s, mu):
    k, b = R(2, s-1), R(2, s*s-1)*mu
    return k, b, k-b


def action(y, left, right, s, mu):
    k, b, h = params(s, mu)
    q, p, d = left
    v, t, e = right
    f, g = h*p+k*(q+q.t), h*t+k*(v+v.t)
    return d@y@e+f@y+y@g+b*(q@y@v+q.t@y@v.t)


def chi(i, j):
    return (-1)**((i % 2)*(j//2)+(i//2)*(j % 2))


def compatible_orders():
    indices = range(4)
    labels = list(product(indices, (-1, 1)))
    out, cnt = [], 0
    for left, right in product(combinations(labels, 2), repeat=2):
        if not all(t*u*chi(m, l) == 1 for (m,t), (l,u) in product(left, right)):
            continue
        cnt += 1
        for a in product((-1, 1), repeat=4):
            if prod(a) != -1 or any(a[l] != u for l, u in right):
                continue
            beta = [sum(a[l]*chi(m, l) for l in indices)//2 for m in indices]
            assert all(abs(x)==1 for x in beta)
            assert all(beta[m] == t for m, t in left)
            neg = [[m for m in indices if a[i]*beta[m]*chi(i, m)<0] for i in indices]
            assert all(len(row) == 1 for row in neg)
            ii = sorted(indices, key=lambda i:i in dict(right))
            jj = [neg[i][0] for i in ii]
            assert set(jj[:2]) == set(dict(left))
            assert sorted(jj) == list(indices)
            sig = lambda i, j: -1 if i == j else 1
            for i, j, m, l in product(indices, indices, (0,1), (2,3)):
                x, y = jj[m], ii[l]
                qab = dict(left)[x]*dict(right)[y]*chi(x, y)
                assert qab*chi(ii[i]^y, jj[j]^x) == sig(i,j)*sig(i,m)*sig(j,l)
            out.append((ii,jj))
    assert len(out) == 2*cnt
    print("Compatible two by two supports", cnt, "sign extensions", len(out))
    return out


def side(n, d, eq):
    maps = [iso(n,d) for _ in range(4)]
    if eq:
        maps[3] = maps[2]
    j = diagonal([-1]*(n//2)+[1]*(n-n//2))
    projs = [R(1,2)*(identity(n)+eps*j) for eps in (-1,1)]
    a = R(1,2)*(maps[0]+maps[1])
    b = R(1,2)*(j@(maps[0]-maps[1]))
    c = R(1,2)*(maps[2]+maps[3])
    e = R(1,2)*(maps[3]-maps[2])
    assert a.t@a+b.t@b == c.t@c+e.t@e == identity(d)
    return maps, projs, j, a,b,c,e


def lifted(a,b,c,e):
    a = stack(a, zero(a.m, a.n))
    b = stack(b, zero(b.m, b.n))
    c = stack(c, e)
    eta = stack(a,b)
    w = c@eta.t
    t,p,d = coordinates(c.m)
    assert eta.t@eta == c.t@c == identity(c.n)
    return a,c,eta,(t.t@w,p,d)


def four_settings(orders):
    for trial, (ii,jj) in enumerate(orders[::8]):
        eq = trial%2 == 0
        y0 = iso(9,1)
        y = mat(3,3,lambda i,j:y0[3*i+j][0])
        assert y.norm2() == 1 and y != y.t
        u,pa,j,a,b,c,e = side(5,3,eq)
        reversed_v,pb,jp,ap,bp,cp,ep = side(4,3,eq)
        v = reversed_v[2:]+reversed_v[:2]
        r,bonus,loss = 0,0,0
        for m, l in product((0,1), (2,3)):
            blocks = {(i,t):pa[m]@u[i]@y@v[t].t@pb[l-2]
                      for i,t in product(range(4),repeat=2)}
            r += R(1,4)*sum(chi(ii[i]^ii[l], jj[t]^jj[m])*z.norm2()
                            for (i,t),z in blocks.items())
            z = R(1,4)*plus(blocks[i,m] for i in range(4))
            zp = R(1,4)*plus(blocks[l,t] for t in range(4))
            bonus += z.norm2()+zp.norm2()
            loss += (z-zp).norm2()
        assert r == 1+ip(y,(a.t@b+b.t@a)@y@(ap.t@bp+bp.t@ap))
        assert 4*bonus == ((a+c)@y).norm2()+(y@(ap+cp).t).norm2()
        vec = a@y@cp.t-c@y@ap.t+j@(a+c)@y@ep.t-e@y@(jp@(ap+cp)).t
        assert 4*loss == vec.norm2()
        e2 = (e@y).norm2()+(y@ep.t).norm2()
        a0,c0,eta,left = lifted(a,b,c,e)
        a1,c1,etap,right = lifted(ap,bp,cp,ep)
        z = eta@y@etap.t
        loss0 = (a0@y@c1.t-c0@y@a1.t).norm2()
        for s in [R(5), R(647,125), R(10)]:
            k,_,_ = params(s,0)
            orig = r+4*k*bonus
            for mu in [0,R(2,5),1]:
                _,beta,_ = params(s,mu)
                lifted_value = 1+2*k+ip(z,action(z,left,right,s,mu))
                assert lifted_value == orig+k*e2-beta*loss0
                if eq:
                    assert lifted_value == orig-4*beta*loss
                if mu == R(2,5):
                    assert lifted_value >= orig-4*params(s,1)[1]*loss
    print("Original versus reduced test, compatible arrays", trial+1, "passed")


def polar_exit():
    # M and M' may differ. Keep both coordinates of L in the range of C.
    def row(n, d):
        t, p, f = coordinates(n)
        c = iso(n,d)
        g = iso(2*d,d)
        a = identity(d,2*d)@g
        l = stack(c@a, c@Mat(g.rows[d:]))
        assert l.t@l == identity(d)
        q = t.t@c@l.t
        return l,a,q,p,f,t.t@c
    count = 0
    for d in [2,3,4]:
        l,a,q,p,f,c = row(d+1,d)
        r,ap,qp,pp,fp,cp = row(d+2,d)
        z = orth(d)@diagonal(range(1,d+1))@orth(d)
        y = l@z@r.t
        assert z != z.t and ap != ap.t and q != q.t
        proj = identity(l.m)-l@l.t
        n = proj@c
        o = orth(d)
        for s,mu in [(R(5,4),1),(R(647,125),R(2,5)),(R(10),0)]:
            k,b,h = params(s,mu)
            orig = action(y,(q,p,f),(qp,pp,fp),s,mu)
            alt = action(y,(c@o@l.t,p,f),(qp,pp,fp),s,mu)
            j = k*identity(d)+b*ap
            pol = a@z@j@z.t
            assert ip(y,alt-orig) == 2*ip(o-identity(d),pol)
            vec = h*(a@z)+z@j.t
            assert proj@orig == proj@f@y@fp+n@vec@r.t
            assert vec@vec.t == (h*h)*(a@z@z.t@a.t)+z@j.t@j@z.t+h*(pol+pol.t)
            if mu:
                # Wrong transpose would fail all these tests.
                assert pol != a@z@j.t@z.t and vec != h*(a@z)+z@j
            count += 1
    print("Polar trace, complementary projection, and square identities", count, "passed")


def positive_limit():
    # Use the first part of the infinite map Q e_i = e_{2i} after
    # independent orthogonal basis changes on the input. Q need only
    # be isometric on the support used in the checks.
    def row(n):
        q = mat(2*n,2*n,lambda i,j:int(i==2*j))
        p = diagonal([1,0]*n)
        d = mat(2*n,2*n,lambda i,j:int(i^1==j))
        o = orth(n)
        u = mat(2*n,2*n,lambda i,j:o[i][j] if max(i,j)<n else int(i==j))
        q = q@u
        assert q@q.t == p and d@p@d == identity(2*n)-p
        assert q.t@q == diagonal([1]*n+[0]*n)
        return q,p,d
    for d in [2,3,4]:
        m,n = d+2,d+1
        q,p,f = left = row(m)
        v,t,g = right = row(n)
        a = identity(2*m,m)@iso(m,d)
        c = identity(2*n,n)@iso(n,d)
        weights = [abs(x) for x in orth(d)[0]]
        j = diagonal(weights)
        y = a@j@c.t
        z,w = a@j@a.t,c@j@c.t
        assert y.norm2()==z.norm2()==w.norm2()==1
        assert z@z == y@y.t and w@w == y.t@y
        s,mu = R(647,125),R(2,5)
        k,b,h = params(s,mu)
        base = action(y,left,right,s,0)
        penalized = action(y,left,right,s,mu)
        assert ip(y,base-penalized) == b*(q.t@y-y@v).norm2()
        sym = ip(z,action(z,left,left,s,0))+ip(w,action(w,right,right,s,0))
        skew = a.t@f@a-c.t@g@c
        assert sym-2*ip(y,base) == ip(j@skew@j,skew) >= 0
        assert a.t@z@(q-q.t)@z@a == c.t@y.t@(q-q.t)@y@c
        o = orth(2*m)
        l = diagonal([int(i%3 != 1) for i in range(2*m)])@o
        assert (l@f@z).norm2()**2 <= (l@f@z@f@l.t).norm2()
        assert (l@q.t@z).norm2() == (l@q.t@y).norm2()
        assert ip(l@q@z,l@q@q.t@z) == (q.t@l.t@l@q@q.t@z@z).trace()
        assert (q-q.t)@q@z == (q@q-identity(2*m))@z
        assert (identity(2*m)-p)@(q-q.t)@q@z == (p-identity(2*m))@z
    print("Sync, real singular-coordinate averaging, sandwich and propagation identities passed")


def finite_alternative():
    # Replace the countable dilation by a finite coisometry. Start
    # with a strict contraction for which the square root is rational.
    def dilate(m):
        t,p,d = coordinates(m)
        r = t@orth(2*m)
        w = R(3,5)*r
        defect = identity(2*m)-R(1,5)*(r.t@r)
        assert w.t@w+defect@defect == identity(2*m)
        u = stack(w,defect)
        v = stack(R(4,5)*identity(m),R(-3,5)*r.t)
        assert u@u.t+v@v.t == identity(3*m)
        a,b,c = coordinates(3*m)
        old = mat(6*m,2*m,lambda i,j: int(i==j+2*m*(j//m)))
        extra = mat(6*m,m,lambda i,j: int(i==j+m))
        q = a.t@(u@old.t+v@extra.t)
        assert old.t@q@old == t.t@w and old.t@c@old == d and old.t@b@old == p
        assert q@q.t == b and q.t@q@old == old and q.t@q != identity(6*m)
        assert (identity(6*m)-b)@(q-q.t)@q@old == (b-identity(6*m))@old
        return old,(t.t@w,p,d),(q,b,c)
    a,l,ll = dilate(2)
    b,r,rr = dilate(3)
    y = iso(6,4).t
    yy = a@y@b.t
    for mu in [0, R(2,5), 1]:
        s = R(647,125)
        assert a.t@action(yy,ll,rr,s,mu)@b == action(y,l,r,s,mu)
    print("Finite coisometric dilation with isometry only on old domain passed")


def modulus():
    # Check the two propagation steps with outward rational bounds.
    eps=R(1,10**20)
    x1=R(25,10**11)
    x2=R(5,10**5)

    def check(x,d,q):
        a=7*x+4*eps
        assert a<d*d
        t=R(21,10)*(d+R(11,2)*x+4*eps)+x+eps
        assert t*t+4*eps<q*q
        print('square margins',d*d-a,q*q-t*t-4*eps)
        return d*d-a,q*q-t*t-4*eps

    assert R(21,10)>R(523,250)
    assert R(5,2)*(R(1,10**10))==x1 and x1*x1>=6*eps
    check(x1,R(42,10**6),R(9,10**5))
    assert x1+x1+eps+R(9,10**5)<2*x2
    check(x2,R(19,1000),R(41,1000))
    assert R(76,100)**2>7*R(82,1000)+4*eps
    assert R(76,100)+R(82,1000)<1
    assert R(648,125)**2-1<26
    assert R(2,5)*eps**2/26>R(1,10**42)
    assert R(7,486)*R(22,7)**2<R(15,100)
    assert R(7,3)>=4*R(1,2)+4*R(1,12)
    print('Checked threshold comparisons and both propagation bounds.')


def witnesses():
    m, n = 2029*949, 64
    p = diagonal([1,0]*(n//2))
    d = mat(n,n,lambda i,j:int((i^1)==j))
    q = zero(n,n)
    for (r,t), (i,j), a, b, flip in [((0,4),(0,3),2021*949,180*949,1),
                                      ((2,6),(2,1),301*2029,900*2029,-1)]:
        q[r][i], q[r][j] = a, b
        q[t][i], q[t][j] = -flip*b,flip*a
    for i in range(4,n//2):
        q[2*i][i] = m
    assert q@q.t == m*m*p
    for s,mu,target,score in [(R(32349,6250),1,11778367955905973535586308415,1157892),
                              (R(647,125),0,11804356652520907987768016976,1338560)]:
        k,b,h = params(s,mu)
        scale = m*m*(s.numerator**2-s.denominator**2)
        assert all(c.denominator==1 for c in [h*scale,k*scale/m,b*scale/(m*m)])
        f = int(h*scale)*p+int(k*scale/m)*(q+q.t)
        coef = int(b*scale/(m*m))

        def apply(y):
            ans = scale*(d@y@d)+f@y+y@f
            if coef:
                ans += coef*(q@y@q+q.t@y@q.t)
            return ans

        y = zero(n,n)
        y[0][0] = 1
        for _ in range(48):
            z = apply(y)
            largest = max(abs(a) for r in z.rows for a in r)
            y = mat(n,n,lambda i,j:z[i][j]*10**14//largest)
        norm = y.norm2()
        evaluation = ip(y,apply(y))
        excess = R(evaluation,norm*scale)+1+2*k-s
        assert norm == target and excess*10**10//1 == score
        print("Rational witness",s,mu,norm,evaluation,excess,score)


def upper():
    s = R(648,125)
    gamma = 4/(s-1)
    u,w,z = R(179,500),R(64,63),R(11,5)
    margins = [s-1-gamma-a for a in [u+gamma*(1+w+1/w),1/u+gamma/z,
                                      1+gamma*(1+1/w+z+1/z)/2]]
    assert min(margins) > 0
    print("Upper endpoint margins", *margins)


if __name__ == "__main__":
    four_settings(compatible_orders())
    polar_exit()
    positive_limit()
    finite_alternative()
    modulus()
    upper()
    witnesses()
