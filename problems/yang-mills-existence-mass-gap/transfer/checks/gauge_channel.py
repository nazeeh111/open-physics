"""Checks for gauge-channel.md. Python standard library, no file output.

Finite checks include exact identities in random noncommuting fields, a
rational finite strip model, and a U(1) field with nonzero integer flux.
The two integrations are numerical diagnostics, not interval enclosures.
"""
from fractions import Fraction as Q
from itertools import product
from math import cos, sin, exp, pi, sqrt
from random import Random


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def mpow(a, n):
    out = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n):
        out = mm(out, a)
    return out


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def strip_check():
    # Count letters have two independent nuisance labels per raw state.
    px, pa = [Q(1, 2)]*2, [Q(1, 4)]*4
    ax = [[Q(23, 24), Q(1, 24)]]*2 + [[Q(1, 24), Q(23, 24)]]*2
    xa = [[ax[a][x] * pa[a] / px[x] for a in range(4)] for x in range(2)]
    K, W = mm(xa, ax), mm(ax, xa)
    checked = 0
    for m, w in [(5, 1), (8, 1), (8, 2), (10, 2), (10, 3)]:
        p = 2*w+1
        Z = trace(mpow(K, 2*m))
        assert Z == trace(mpow(W, 2*m))
        d = mm(mpow(K, w), xa)
        c = mm(ax, mpow(K, w))
        pi0 = {(x, a, y): px[x]*d[x][a]*c[a][y]
               for x, a, y in product(range(2), range(4), range(2))}
        assert sum(pi0.values()) == 1
        H, B = mpow(W, m), mpow(K, m-p)
        b2 = h2 = hb = bt = Q(0)
        err = Q(0)
        marginal = [[Q(0)] * 4 for _ in range(4)]
        for (x, a, y), (X, A, Y) in product(pi0, repeat=2):
            weight = pi0[x, a, y]*pi0[X, A, Y]
            b, t, h = B[y][X]/px[X], B[Y][x]/px[x], H[a][A]/pa[A]
            b2 += weight*b*b
            h2 += weight*h*h
            hb += weight*h*b
            bt += weight*b*t
            err += weight*(sqrt(b*t)-float(h))**2
            marginal[a][A] += weight*b*t/Z
            checked += 1
        assert h2 == hb == bt == Z
        assert b2 == trace(mpow(K, 2*(m-p)))
        assert err/Z <= 2*(b2/Z-1)+1e-13
        assert b2 > Z  # Failure if the two strip widths are omitted.
        for a, b in product(range(4), repeat=2):
            assert marginal[a][b] == pa[a]*H[a][b]**2/pa[b]/Z
    print("stationary-strip comparison:", checked, "exact pairs, all trace identities")


# Quaternion subgroup {+/-1,+/-i,+/-j,+/-k}, indexed by signed {1,2,3,4}.
def mul(a, b):
    sign = -1 if a*b < 0 else 1
    i, j = abs(a)-1, abs(b)-1
    if i and j and (i == j or (i-j) % 3 == 1):
        sign *= -1
    return sign * (1 + (i ^ j))


def inv(a):
    return a if abs(a) == 1 else -a


def step(x, i, s=1):
    return tuple(a+(s if j == i else 0) for j, a in enumerate(x))


def spatial_fill_check():
    rng = Random(34015)
    checked = crossings = noncommuting = 0
    for sizes in [(2, 2, 2, 2), (2, 3, 2, 4), (3, 3, 4, 3), (5, 4, 3, 4)]:
        base = (0,)*4
        corners = list(product(*(range(s+1) for s in sizes)))
        U = {(x, i): rng.choice((1, -1, 2, -2, 3, -3, 4, -4))
             for x in corners for i in range(4) if x[i] < sizes[i]}
        def run(x, path):
            z = 1
            for i in path:
                z = mul(z, U[x, i])
                x = step(x, i)
            return z
        def word(x):
            return [i for i in reversed(range(4)) for _ in range(x[i] % sizes[i])]
        def root(x):
            return tuple(t-t % n for t, n in zip(x, sizes))
        def value(x):
            return run(root(x), word(x))
        tree = set()
        for x in corners:
            y = root(x)
            for i in word(x):
                tree.add((y, i))
                y = step(y, i)
            assert y == x
        fixed = set(tree)
        for x in corners:
            if root(x) == x:
                for i in range(4):
                    if x[i] == 0:
                        y = x
                        for _ in range(sizes[i]):
                            fixed.add((y, i))
                            y = step(y, i)
        v = {e: 0 if e in fixed else rng.randrange(-5, 6) for e in U}
        for x in product(*(range(n) for n in sizes)):
            for i in range(4):
                y = step(x, i)
                crossing = y[i] == sizes[i]
                crossings += crossing
                old_path = word(x)+[i]
                reference = [i]*sizes[i] if crossing else []
                target = reference+word(y)
                edge = mul(mul(value(x), U[x, i]), inv(value(y)))
                z = mul(edge, inv(run(base, reference)))
                assert z == mul(run(base, old_path), inv(run(base, target)))
                if crossing and z != mul(inv(run(base, reference)), edge):
                    noncommuting += 1
                # Perform the interchanges explicitly. The signed sum of
                # the inserted curls must be exactly the residual variation.
                curls = []
                path = old_path[:]
                used = set()
                def interchange(j):
                    p = base
                    for t in path[:j]:
                        p = step(p, t)
                    a, b = path[j:j+2]
                    assert a != b
                    face = (p, min(a, b), max(a, b))
                    assert face not in used
                    used.add(face)
                    curls.append(v[p, a] + v[step(p, a), b]
                                 - v[step(p, b), a] - v[p, b])
                    path[j], path[j+1] = b, a
                j = len(path)-1
                while j > 0 and path[j-1] < i:
                    interchange(j-1)
                    j -= 1
                if crossing:
                    for k in range(sizes[i]):
                        j = path.index(i, k)
                        while j > k:
                            interchange(j-1)
                            j -= 1
                assert path == target
                assert sum(curls) == v[x, i], (sizes, x, i)
                assert len(curls) <= 4*max(sizes)**(2 if crossing else 1)
                checked += 1
    assert noncommuting > 0
    print("4D rooted boxes:", checked, "exact fillings,", crossings, "crossings,",
          noncommuting, "incorrect reversed frame products detected")


def binary_check():
    # Long-range signed many-body weights. All odds are rational.
    # 7/10 > log 2 bounds the discrete second log differences.
    rng = Random(9713)
    trials = 0
    for n in (3, 4, 5, 6):
        sites = list(range(n))
        configs = list(product((0, 1), repeat=n))
        for _ in range(8):
            terms = [(tuple(sorted(rng.sample(sites, rng.choice((1, 2, 3))))),
                      rng.choice((-1, 1))) for _ in range(n+2)]
            h = {x: sum(c for inds, c in terms if all(x[j] for j in inds))
                 for x in configs}
            weights = {x: Q(2)**h[x] for x in configs}
            f = {x: Q(sum(x[j] for j in sites if j >= n-2)**2, 4) for x in configs}
            def flipped(x, i):
                return x[:i]+(1-x[i],)+x[i+1:]
            a = [max(abs(f[x]-f[flipped(x, i)]) for x in configs) for i in sites]
            b = {(i,j): Q(7,10) * max(abs(h[x]+h[flipped(flipped(x,i),j)]
                                              -h[flipped(x,i)]-h[flipped(x,j)])
                                      for x in configs)
                 for i,j in product(sites,repeat=2) if i != j}
            W = {(i,k): sum(b[i,j] for j in sites if j != i and abs(j-i)>=abs(k-i))/4
                 for i,k in product(sites,repeat=2) if i != k}
            def bound(i, seen):
                return a[i]+sum(W[i,j]*bound(j, seen | {j}) for j in sites if j not in seen)
            for i in sites:
                p = [sum(weights[x] for x in configs if x[i] == t) for t in (0,1)]
                m = [sum(weights[x]*f[x] for x in configs if x[i] == t)/p[t] for t in (0,1)]
                assert abs(m[0]-m[1]) <= bound(i, {i})
                trials += 1
    print("many-body deletion:", trials, "exact signed conditional differences bounded")


def poisson_check():
    rng = Random(876)
    def point():
        x = [rng.gauss(0,1) for _ in range(4)]
        n = sqrt(sum(t*t for t in x))
        return [t/n for t in x]
    for _ in range(150):
        x, z, y = point(), point(), point()
        mu = lambda t: [(2+s*a)*(2+s*b)/2 for a,b in zip(t,y) for s in (-1, 1)]
        left = sum((a-b)**2/b for a,b in zip(mu(x),mu(z)))
        right = sum((a-b)**2*(4-c*b)/(4-b*b) for a,b,c in zip(x,z,y))
        assert abs(left-right)<1e-13
        assert right <= 5/3*sum((a-b)**2 for a,b in zip(x,z))+1e-13
    # Wilson one-link conditional with six identity staples in SU(2).
    # The Haar class density is proportional to sin(t)^2 dt.
    for beta in (5, 40, 400, 4000, 40000):
        values = []
        for j in range(2400):
            t = (j+.5)*min(pi, 10/sqrt(beta))/2400
            x = sin(t)**2
            values.append((x, x*exp(-12*beta*sin(t/2)**2)))
        z = sum(w for x,w in values)
        m1 = sum(w*x for x,w in values)/z
        m2 = sum(w*x*x for x,w in values)/z
        linear = sqrt(beta*m1/(3+beta*m1))
        signal = beta**2*(m2-m1**2)
        quadratic = sqrt(signal/(signal+6+3/(4*beta)+(1+4*beta)*m1))
        print(f"SU(2) count witnesses beta={beta}: linear {linear:.9f}, class {quadratic:.9f}")
    assert abs(linear-1/sqrt(7))<1e-5
    assert abs(quadratic-1/7)<2e-5
    assert linear > .35 and quadratic < .15


def u1_check():
    # Integer turns modulo M. A constant spatial background has 12-flux 1.
    # Random gauge rotations make individual principal loop representatives jump.
    rng = Random(512)
    n = 5
    M = 1000000
    coords = list(product(range(n), repeat=3))
    def near(x):
        return (x+M//2) % M-M//2
    def shift(x,i):
        return tuple((v+(i==j)) % n for j,v in enumerate(x))
    count = wrong = 0
    for repeat in range(10):
        X = {(x,i): rng.randrange(-250,251) for x in coords for i in range(3)}
        for x in coords:
            X[x,1] += x[0]*M//n**2
            if x[0] == n-1:
                X[x,0] -= x[1]*M//n
        Y = {(x,i): a+rng.randrange(-200,201)+(37120 if i==0 else 0)
             for (x,i),a in X.items()}
        def face(U,x,i,j):
            return near(U[x,i]+U[shift(x,i),j]-U[shift(x,j),i]-U[x,j])
        def lift(U):
            P = {(y,z): near(sum(U[(x,y,z),0] for x in range(n)))
                 for y,z in product(range(n), repeat=2)}
            p = {}
            for y,z in product(range(n), repeat=2):
                if y == z == 0:
                    p[y,z] = P[y,z]
                else:
                    v,w,i = (y,z-1,2) if z else (y-1,z,1)
                    p[y,z] = p[v,w]+sum(face(U,(x,v,w),i,0) for x in range(n))
                assert near(p[y,z]-P[y,z]) == 0
            return sum(p.values()),sum(P.values())
        xx, yy = lift(X), lift(Y)
        frames = [{x:rng.randrange(M) for x in coords} for _ in range(2)]
        g = {x:frames[0][x]-frames[1][x] for x in coords}
        for U,f in zip((X,Y), frames):
            for (x,i) in U:
                U[x,i] += f[x]-f[shift(x,i)]
        assert lift(X) == xx and lift(Y) == yy
        assert sum(face(X,(x,y,0),0,1) for x,y in product(range(n),repeat=2)) == M
        temporal = [near(g[x]+Y[x,0]-g[shift(x,0)]-X[x,0]) for x in coords]
        assert 6*max(map(abs,temporal)) < M
        assert (yy[0]-xx[0]-sum(temporal)) % (n*n*M) == 0
        wrong += (yy[1]-xx[1]-sum(temporal)) % (n*n*M) != 0
        count += 1
    assert wrong > 0
    print("U(1) lifts:", count, "exact nonzero-flux examples,",wrong,
          "principal-only failures")
    # A numerical check of -p'' and the imaginary Fourier coefficients.
    checked = 0
    for beta in (2,5,10,20):
        grid = [-pi+2*pi*(j+.5)/4096 for j in range(4096)]
        wt = [exp(beta*(cos(x)-1))/len(grid) for x in grid]
        for k in range(0,9):
            p = sum(w*cos(k*x) for x,w in zip(grid,wt))
            b = -sum(w*x*sin(k*x) for x,w in zip(grid,wt))
            d = sum(w*cos(k*x)*(beta*cos(x)-beta**2*sin(x)**2)
                    for x,w in zip(grid,wt))
            assert abs(k*k*p-d)<1e-12
            if k<=beta/2:
                assert abs(b)/p<2*(1/sqrt(beta)+k/beta)
            checked += 1
    print("U(1) kinetic Fourier integrations:",checked)


if __name__ == "__main__":
    strip_check()
    spatial_fill_check()
    binary_check()
    poisson_check()
    u1_check()
