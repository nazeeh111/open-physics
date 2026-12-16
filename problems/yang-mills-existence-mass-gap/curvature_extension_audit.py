"""Independent exact controls on cancellation, extension and corner signs."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import cos, sin

rng = Random(0xC0FFEE)


def subboxes(box):
    choices = []
    for u, v in box:
        if v - u == 1:
            choices.append([(u, v)])
        else:
            w = (v + u) // 2
            choices.append([(u, w), (w, v)])
    return product(*choices)


def coords(box):
    return list(product(*(range(u, v) for u, v in box)))


def diffs(box):
    for a in coords(box):
        for i, (_, v) in enumerate(box):
            if a[i] + 1 < v:
                yield a, a[:i] + (a[i] + 1,) + a[i+1:]


def tile(sh):
    box = tuple((0, m) for m in sh)
    sites = coords(box)
    u, v, z = [{a: rng.randrange(-21, 22) for a in sites} for _ in range(3)]
    w = {a: u[a] * v[a] for a in sites}
    def avg(b):
        c = coords(b)
        return F(sum(z[x] for x in c), len(c))
    def detail(parent):
        pp = coords(parent)
        k = max(v-u for u, v in parent)
        w0 = F(sum(w[x] for x in pp), len(pp))
        z0 = avg(parent)
        bnd = sum(abs(w[x] - w0) for x in pp)
        assert bnd <= k * sum(abs(w[x] - w[y]) for x, y in diffs(parent))
        assert bnd <= 2 * sum(abs(w[x]) for x in pp)
        if k == 1:
            return 0
        kids = [(b,avg(b)-z0) for b in subboxes(parent)]
        assert sum(len(coords(b))*d for b,d in kids) == 0
        pv = sum(d * sum(w[x] for x in coords(b)) for b,d in kids)
        assert abs(pv) <= bnd * max(abs(d) for _,d in kids)
        return pv + sum(detail(b) for b,_ in kids)
    return avg(box)*sum(w.values())+detail(box) == sum(z[x]*w[x] for x in sites)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def jet(n):
    # f'' diagonal with norm at most 1, F=f+|x|².
    d = [F(rng.randrange(10,31),10) for _ in range(n)]
    assert all(F(1) <= t <= F(3) for t in d)
    u = [rng.randrange(-33,34) for _ in range(n)]
    grad = [t*w for w,t in zip(u,d)]
    assert dot(u,grad)/2 >= dot(grad,grad)/18
    # z-x minimizing T_x(z)+9|z-x|²/2-T_y(z) when u=x-y.
    a = [-d/9 for d in grad]
    assert dot(u,grad)/2 + dot(a,grad) + 9*dot(a,a)/2 >= 0


def corner():
    # Quaternion algebra in SU(2), X=i, Y=j. Exact pullback along
    # exp(δk−ti) exp(−tj) exp(ti) exp(tj) gives this curvature.
    for k in range(1,41):
        d = 2.0**(-k)
        second = cos(d)-sin(d)/d+4*sin(d)
        assert abs(second/d-4) <= 2*d + 2e-4
    # Exact Taylor jet at 0 of exp(-ti) exp(-tj) exp(ti) exp(tj)
    # to order two: scalar −2 from self terms, +2 from opposed pairs.
    v = [(-1,0),(0,-1),(1,0),(0,1)]
    sc = F(-2)
    xi = 0
    for k, x in enumerate(v):
        for y in v[k+1:]:
            sc -= dot(x,y)
            xi += x[0]*y[1]-x[1]*y[0]
    assert (sc,xi) == (0,2)


if __name__ == "__main__":
    assert all(tile((m,m+3)) and tile((2*m,m+2,m-1)) for m in range(8,14))
    print("12 irregular partitions and exact product-array cancellation pass")
    for _ in range(90):
        jet(rng.randrange(1,48))
    print("90 exact tangent and extension controls pass")
    corner()
    print("40 corner samples and the exact quaternion jet pass")
