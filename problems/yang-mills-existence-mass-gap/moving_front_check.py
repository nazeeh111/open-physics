#!/usr/bin/env python3
"""Finite SU(2) tests of the translated Wilson window.

Use H=4 spatial tori with fields depending on the residue of x_1+x_2.
Sums are divided by the transverse multiplicity H². The temporal
gauge is randomized, then the output is inverted in chronological order.
The checks concern algebra and small-field scaling at fixed size only.
"""
from math import atan2, cos, sin, sqrt
from random import Random

H = 4
K = 4
I = (1., 0., 0., 0.)
sites = range(H)
axes = range(3)
pairs = ((0, 1), (0, 2), (1, 2))
edges = [(x, i) for i in axes for x in sites]
ne = 3 * len(edges)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def plus(x, y, t=1.):
    return [a+t*b for a, b in zip(x, y)]


def minus(x, y):
    return plus(x, y, -1.)


def norm(x):
    return sqrt(dot(x, x))


def mul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g+c*e+d*f-b*h, a*h+d*e+b*g-c*f)


def inv(q):
    a,b,c,d = q
    n = dot(q, q)
    return (a/n, -b/n, -c/n, -d/n)


def exp(v):
    t = norm(v)
    w = sin(t)/t if t else 1.
    return (cos(t), *(w*z for z in v))


def log(q):
    t = norm(q[1:])
    w = atan2(t, q[0])/t if t else 1.
    return [w*z for z in q[1:]]


def flat(blocks):
    return [a for b in blocks for a in b]


def exps(a):
    return [exp(a[i:i+3]) for i in range(0, len(a), 3)]


def logs(x):
    return flat(log(q) for q in x)


def prod(a, b):
    return [mul(x,y) for x,y in zip(a,b)]


def inverse(a):
    return [inv(x) for x in a]


def target(x, i):
    return (x + int(i in (0,1))) % H


def idx(x, i):
    return i*H+x


def gauge(g, a):
    return [mul(mul(g[x], a[idx(x,i)]), inv(g[target(x,i)]))
            for x,i in edges]


def shift(a, z):
    return [a[idx((x+z)%H, i)] for x,i in edges]


def curvature(a):
    out = []
    for i,j in pairs:
        for x in sites:
            p = mul(a[idx(x,i)], a[idx(target(x,i),j)])
            q = mul(a[idx(x,j)], a[idx(target(x,j),i)])
            out.append(mul(p,inv(q)))
    return out


def action(a, b):
    s = sum(1-p[0] for row in a[1:-1] for p in curvature(row))
    for t in range(K):
        nxt = gauge(b[t],a[t+1])
        s += sum(1-dot(x,y) for x,y in zip(a[t],nxt))
    return s


def trans(a):
    return list(zip(*a))


def mat(a, b):
    bt = trans(b)
    return [[dot(x,y) for y in bt] for x in a]


def apply(a, x):
    return [dot(row,x) for row in a]


def basis(n, j):
    return [float(i==j) for i in range(n)]


def solve(a, z):
    # Positive definite matrices with nonzero pivots.
    b = [list(row)+[v] for row,v in zip(a,z)]
    n = len(b)
    for i,row in enumerate(b):
        assert row[i] > 1e-10
        for j in range(i+1,n):
            if b[j][i]:
                r = b[j][i]/row[i]
                b[j][i:] = plus(b[j][i:],row[i:],-r)
    out = [0.]*n
    for i in reversed(range(n)):
        out[i] = (b[i][-1]-dot(b[i],out))/b[i][i]
    assert norm(minus(apply(a,out),z)) < 2e-11
    return out


def operators(a):
    def diff(i, v):
        y = []
        for x in sites:
            j = target(x,i)
            q = a[idx(x,i)]
            c = mul(mul(q,(0.,*v[3*j:3*j+3])),inv(q))
            y.extend(minus(c[1:],v[3*x:3*x+3]))
        return y

    def curl(v):
        u = [v[i*3*H:(i+1)*3*H] for i in axes]
        return flat(minus(diff(i,u[j]),diff(j,u[i])) for i,j in pairs)

    d = trans([flat(diff(i,basis(3*H,j)) for i in axes) for j in range(3*H)])
    D = trans([curl(basis(ne,j)) for j in range(ne)])
    B = mat(trans(D),D)
    P = [plus(x,y) for x,y in zip(B,mat(d,trans(d)))]
    return d,D,B,P


def run(eps, clamp=False):
    rng = Random(424242)
    def field(num, scale):
        return [exp([scale*rng.uniform(-1,1) for _ in axes]) for _ in range(num)]

    a = [field(3*H,eps) for _ in range(K+1)]
    b = [field(H,.45) for _ in range(K)]
    h = [H*[I]]
    for z in b:
        h.append(prod(h[-1],z))
    raw = [gauge(inverse(g),y) for g,y in zip(h,a)]
    base = raw[0]
    g = base[:H]
    vs = gauge(g,shift(base,1))
    delta = logs(prod(vs,inverse(base)))
    F = logs(curvature(base))
    for z,w in zip(delta[3*H:], F[:6*H]):
        assert abs(z-w)<1e-12
    d,D,B,P = operators(base)
    # Delete both orientations of one mixed block associated to a face.
    # This forced mask separately tests the sparse residual sign.
    Pc = [list(r) for r in P]
    if clamp:
        for i in range(3):
            for j in range(3):
                Pc[3*H+i][6*H+3+j] = Pc[6*H+3+j][3*H+i] = 0.
    E = [minus(x,y) for x,y in zip(Pc,P)]
    A = []
    for i in range(K-1):
        for x in range(ne):
            row = [0.]*(ne*(K-1))
            row[ne*i:ne*(i+1)] = Pc[x]
            row[ne*i+x] += 2
            for j in (i-1,i+1):
                if 0 <= j < K-1:
                    row[ne*j+x] -= 1
            A.append(row)
    flatU = solve(A,delta+[0.]*(ne*(K-2)))
    U = [delta]+[flatU[i:i+ne] for i in range(0,len(flatU),ne)]+[[0.]*ne]
    W = []
    for t in range(K):
        v = [0.]*ne
        for z in U[t+1:K]:
            v = minus(v,z)
        W.append(apply(trans(d),v))

    def frame(history):
        t = len(history)
        if t <= 1:
            return H*[I]
        phi = [0.]*(3*H)
        for s in (1,2,4):
            avg = [0.]*ne
            for z in history[max(t-s,0):t]:
                avg = plus(avg,z,1./s)
            def resolvent(scale):
                rows = [plus(r,basis(ne,i),1./scale**2)
                        for i,r in enumerate(Pc)]
                return solve(rows,avg)
            part = resolvent(s)
            if s>1:
                part = minus(part,resolvent(s//2))
            phi = plus(phi,apply(trans(d),part))
        return exps(phi)

    def spatial_factor(R,t):
        return [mul(mul(inv(R[x]),p),R[x]) for (x,i),p in zip(edges,exps(U[t]))]

    def temporal_factor(R,t):
        if not t:
            return prod(inverse(g),exps(W[0]))
        return prod(prod(inverse(R),exps(W[t])),R)

    history,frames,newA,newB = [],[],[],[]
    for t in range(K+1):
        G = frame(history)
        frames.append(G)
        R = prod(G,h[t])
        if t == 0:
            newA.append(shift(raw[0],1))
        else:
            newA.append(prod(spatial_factor(R,t),raw[t]))
        history.append(logs(prod(gauge(h[t],raw[t]),inverse(base))))
        if t<K:
            newB.append(prod(temporal_factor(R,t),b[t]))

    # Invert without access to any current unknown in an earlier coefficient.
    recovered = []
    oldh = H*[I]
    for t in range(K+1):
        R = prod(frame(recovered),oldh)
        y = shift(newA[0],-1) if not t else prod(inverse(spatial_factor(R,t)),newA[t])
        assert norm(minus(flat(y),flat(raw[t])))<1e-10
        recovered.append(logs(prod(gauge(oldh,y),inverse(base))))
        if t<K:
            z = prod(inverse(temporal_factor(R,t)),newB[t])
            assert norm(minus(flat(z),flat(b[t])))<1e-10
            oldh = prod(oldh,z)

    vals = [logs(prod(gauge(G,x),inverse(base))) for G,x in zip(frames,a)]
    jets = [logs(prod(G,inverse(G1))) for G,G1 in zip(frames,frames[1:])]
    J = [minus(minus(U[t+1],U[t]),apply(d,W[t])) for t in range(K)]
    wrong = [plus(minus(U[t+1],U[t]),apply(d,W[t])) for t in range(K)]
    kinetic = [minus(minus(vals[t+1],vals[t]),apply(d,jets[t])) for t in range(K)]
    for t in range(1,K):
        assert norm(minus(minus(J[t],J[t-1]),plus(apply(B,U[t]),apply(E,U[t]))))<1e-11
    DUs = [apply(D,x) for x in U]
    mixed = sum(dot(q,r) for q,r in zip(kinetic,J))
    mixed += sum(dot(apply(D,vals[t]),DUs[t]) for t in range(1,K))
    rhs = -dot(vals[K],U[K-1]) - sum(dot(vals[t],apply(E,U[t])) for t in range(1,K))
    rhs -= sum(dot(apply(d,v),j) for v,j in zip(jets,J))
    assert abs(mixed-rhs)<1e-12
    energy = sum(dot(x,x) for x in J+DUs[1:K])
    exact = -dot(U[0],J[0])-sum(dot(U[t],apply(E,U[t])) for t in range(1,K))
    exact -= sum(dot(apply(d,w),j) for w,j in zip(W,J))
    assert abs(energy-exact)<1e-12
    if clamp:
        assert abs(sum(dot(U[t],apply(E,U[t])) for t in range(1,K)))>1e-13
    def predicted(Q):
        v = sum(dot(r,y)+.5*dot(y,y) for r,y in zip(kinetic,Q))
        for t in range(1,K):
            v += dot(plus(F,apply(D,vals[t])),DUs[t])+.5*dot(DUs[t],DUs[t])
        return v
    shiftcost = action(newA,newB)-action(raw,b)
    return abs(shiftcost-predicted(J)), abs(shiftcost-predicted(wrong))


def main():
    for mask in (False,True):
        errors = [run(2.**(-j),mask) for j in (5,6,7,8)]
        print('forced sparse mask',mask)
        for j,(ok,bad) in enumerate(errors,5):
            print(f'  eps=2^-{j}  signed error {ok:.5g}, wrong-sign error {bad:.5g}')
        ratios = [(a/c,b/d) for (a,b),(c,d) in zip(errors,errors[1:])]
        assert all(6.0<r<11 and 3.0<s<5.0 for r,s in ratios[-2:])
        assert errors[-1][0]*10<errors[-1][1]
    print('All maps recovered and both summation identities passed.')


if __name__=='__main__':
    main()
