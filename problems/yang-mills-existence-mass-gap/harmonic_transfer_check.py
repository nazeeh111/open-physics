"""Check the harmonic normal map on a finite noncommuting SU(2) strip.

Python 3 standard library. This is a floating-point local check of identities,
orders of remainders, and one Jacobian. It is not a spectral extrapolation.
"""
from math import cos, sin, sqrt, log
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def vecdot(a, b):
    return sum(dot(x, y) for x, y in zip(a, b))


def scale(c, a):
    return tuple(c*x for x in a)


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))


def minus(a, b):
    return tuple(x-y for x, y in zip(a, b))


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def expq(a):
    r = sqrt(dot(a, a))
    return (cos(r), *scale(sin(r)/r if r else 1., a))


def mul(u, v):
    a, b, c, d = u
    x, y, z, w = v
    return (a*x-b*y-c*z-d*w, a*y+b*x+c*w-d*z,
            a*z-b*w+c*x+d*y, a*w+b*z-c*y+d*x)


def transpose(A):
    return list(zip(*A))


def mm(A, B):
    cols = transpose(B)
    return [[dot(a, b) for b in cols] for a in A]


def mv(A, v):
    cols = transpose(v)
    return [tuple(dot(a, b) for b in cols) for a in A]


def identity(m):
    return [[float(i == j) for j in range(m)] for i in range(m)]


def inverse(A):
    rows = [list(r)+e for r, e in zip(A, identity(len(A)))]
    for i, row in enumerate(rows):
        assert row[i] > 1e-10
        rows[i] = scale(1/row[i], row)
        for j in range(len(rows)):
            if j != i:
                rows[j] = minus(rows[j], scale(rows[j][i], rows[i]))
    return [r[len(A):] for r in rows]


def logdet(A):
    B = [list(r) for r in A]
    value = 0.
    for i, row in enumerate(B):
        # The matrices used here are close to identity.
        assert row[i] > 0
        value += log(row[i])
        for j in range(i+1, len(B)):
            B[j][i+1:] = minus(B[j][i+1:], scale(B[j][i]/row[i], row[i+1:]))
    return value


def jacobian_haar(x):
    r = sqrt(dot(x, x))
    return 2*log(sin(r)/r) if r else 0.


class Strip:
    """Fields depend on x1+x2+x3 modulo three. All three spatial steps advance by one."""

    def __init__(self, n):
        self.n = n
        self.z0 = (0., 0., 0.)
        self.a = {(j, x, i): 9*j+3*x+i for j in range(n+1)
                  for x in range(3) for i in range(3)}
        self.v = {(j, x): len(self.a)+3*j+x for j in range(n) for x in range(3)}
        self.m = len(self.a)+len(self.v)
        self.free = list(range(9, 9*n))+list(self.v.values())
        self.faces = []
        for j in range(n+1):
            for x in range(3):
                for i in range(3):
                    if j < n:
                        self.faces.append((self.v[j, x], self.a[j+1, x, i],
                                           self.v[j, (x+1)%3], self.a[j, x, i]))
                    if 0 < j < n:
                        for k in range(i+1, 3):
                            self.faces.append((self.a[j, x, i], self.a[j, (x+1)%3, k],
                                               self.a[j, (x+1)%3, i], self.a[j, x, k]))
        self.sign = (1., 1., -1., -1.)
        D = []
        for face in self.faces:
            row = [0.]*self.m
            for i, s in zip(face, self.sign):
                row[i] += s
            D.append(row)
        # On the nonconstant frequency the positive operator d* d has symbol 9.
        self.weight = (1/32)/sqrt(9+n**-2)
        G = []
        for (j, x), k in self.v.items():
            row = [0.]*self.m
            row[k] = 1.
            for i in range(3):
                row[self.a[j, x, i]] -= self.weight
                row[self.a[j, (x-1)%3, i]] += self.weight
            G.append(row)
        self.D, self.A = D, D+G
        self.A0 = [[r[i] for i in self.free] for r in self.A]
        self.AT = transpose(self.A0)
        self.K0 = inverse(mm(self.AT, self.A0))
        self.B1 = mm(self.K0, self.AT)
        I = identity(len(self.free))
        assert max(abs(a-b) for row, eye in zip(mm(self.B1, self.A0), I)
                   for a, b in zip(row, eye)) < 1e-12

    def inject(self, v):
        answer = [self.z0]*self.m
        for i, a in zip(self.free, v):
            answer[i] = a
        return answer

    def boundary(self, left, right):
        u = [self.z0]*self.m
        u[0:9] = left
        u[9*self.n:9*self.n+9] = right
        b = self.inject(mv(self.B1, mv(self.A, u)))
        u = list(map(minus, u, b))
        residual = mv(self.AT, mv(self.A, u))
        assert vecdot(residual, residual) < 1e-25
        return u

    def quadratic(self, z):
        values = []
        for face in self.faces:
            x = [scale(s, z[i]) for i, s in zip(face, self.sign)]
            v = self.z0
            for j in range(4):
                for k in range(j+1, 4):
                    v = plus(v, cross(x[j], x[k]))
            values.append(v)
        return values

    def correction(self, z, u, omit=False):
        q = self.quadratic(z)
        raw = mv([r[:len(q)] for r in self.AT], q)
        if not omit:
            extra = [self.z0]*self.m
            for f, d in zip(self.faces, mv(self.D, u)):
                for j in range(4):
                    for k in range(j+1, 4):
                        a, b = f[j], f[k]
                        c = .5*self.sign[j]*self.sign[k]
                        first = scale(c, cross(plus(z[b], u[b]), d))
                        second = scale(c, cross(d, plus(z[a], u[a])))
                        extra[a] = plus(extra[a], first)
                        extra[b] = plus(extra[b], second)
            raw = [plus(v, extra[i]) for v, i in zip(raw, self.free)]
        return mv(self.K0, raw)

    def full_action(self, z):
        ans = 0.
        eye = (1., 0., 0., 0.)
        for f in self.faces:
            v = eye
            for i, s in zip(f, self.sign):
                v = mul(v, expq(scale(s, z[i])))
            delta = minus(v, eye)
            ans += .5*dot(delta, delta)
        for (j, x), k in self.v.items():
            c = self.z0
            for i in range(3):
                c = plus(c, minus(z[self.a[j, x, i]], z[self.a[j, (x-1)%3, i]]))
            q = mul(expq(z[k]), expq(scale(-self.weight, c)))
            ans += .5*dot(minus(q, eye), minus(q, eye))
        return ans

    def diff_matrix(self, z, u):
        # The correction is quadratic at fixed boundary, so central differences
        # with opposite unit coordinate vectors give its derivative exactly
        # in real arithmetic.
        rows = []
        for k in self.free:
            for v in identity(3):
                left, right = z[:], z[:]
                left[k] = minus(left[k], v)
                right[k] = plus(right[k], v)
                a, b = self.correction(left, u), self.correction(right, u)
                rows.append([.5*(r-l) for x, y in zip(a, b) for l, r in zip(x, y)])
        assert abs(sum(row[i] for i, row in enumerate(rows))) < 1e-12
        return transpose(rows)


    def trial(self, data, lam, jacobian):
        l, r, h = ([scale(lam, x) for x in w] for w in data)
        u = self.boundary(l, r)
        uh = list(map(plus, u, self.inject(h)))
        z = uh[:]
        for _ in range(12):
            q = self.correction(z, u)
            z = list(map(minus, uh, self.inject(q)))
        q = self.correction(z, u)
        az = mv(self.A, z)
        aq = mv(self.A0, q)
        ah = mv(self.A, uh)
        diff = [minus(plus(a, b), c) for a, b, c in zip(az, aq, ah)]
        assert vecdot(diff, diff) < 1e-24
        sz = vecdot(mv(self.D, z), self.quadratic(z))
        su = vecdot(mv(self.D, u), self.quadratic(u))
        assert abs(vecdot(az, aq)-(sz-su)) < 1e-13
        exact = self.full_action(z)
        bare = exact-.5*vecdot(ah, ah)-su
        wrong = exact-.5*vecdot(ah, ah)+su
        qo = self.correction(z, u, True)
        omit = vecdot(az, mv(self.A0, qo))-(sz-su)
        normal = 0.
        if jacobian:
            E = self.diff_matrix(z, u)
            J = list(map(plus, E, identity(len(E))))
            normal = logdet(J)
            assert abs(normal) > 1e-12
            # Compare the linearized change along a perturbation in all links.
            eps = .01
            dz = self.inject(h)
            q1 = self.correction([plus(x, scale(eps, dx)) for x, dx in zip(z, dz)], u)
            q2 = self.correction([minus(x, scale(eps, dx)) for x, dx in zip(z, dz)], u)
            dh = [a for v in h for a in v]
            actual = [(a-b)/(2*eps) for v, w in zip(q1, q2) for a, b in zip(v, w)]
            assert max(abs(a-dot(row, dh)) for row, a in zip(E, actual)) < 1e-11
        haar = sum(jacobian_haar(z[i]) for i in self.free)
        return bare, wrong, omit, normal, bare+lam**2*(normal-haar)


def main():
    rng = Random(5703224)
    rows = []
    for n in (2, 3):
        strip = Strip(n)

        def vectors(k):
            return [tuple(rng.uniform(-1., 1.) for _ in range(3)) for _ in range(k)]

        data = vectors(9), vectors(9), vectors(len(strip.free))
        costs = [strip.trial(data, .0002/(2**j), True) for j in range(3)]
        for a, b in zip(costs, costs[1:]):
            ratio = tuple(x/y for x, y in zip(a, b))
            rows.append(ratio)
            assert 13 < ratio[0] < 19
            assert 6 < ratio[1] < 10
            assert 6 < ratio[2] < 10
            assert 3.5 < ratio[3] < 4.5
            assert 12 < ratio[4] < 20
    print("Each row reports the ratio upon halving amplitude.")
    print("bare, wrong boundary sign, omitted source, logdet, corrected residual")
    for row in rows:
        print(" ".join(f"{r:.5f}" for r in row))


if __name__ == "__main__":
    main()
