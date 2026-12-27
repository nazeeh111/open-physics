"""Exact obstruction to replacing one spectral basis by a tight frame."""
from fractions import Fraction as F


def verify():
    s = F(5197043, 10**6)
    t = 2/s
    d = 8/(s-1)
    assert s > 5 and s**3-2*s**2-17*s+2 > 0
    q = F(197, 200)
    p = F(7)
    w = (1-q*q)/(p*p-q*q)
    assert 0 < w < 1
    # In order a, b, c, e. All signs between the two selected labels are +.
    k = [(u, (1, 0, z*h, 0), 2/(1+h), z)
         for z in (1, -1) for h, u in ((q, (1-w)/2), (p, w/2))]
    k += [(F(1), (0, 1, 0, 0), t, 1), (F(1), (0, 0, 0, 1), 0, 1)]
    for i in range(4):
        for j in range(4):
            assert sum(u*v[i]*v[j] for u, v, _, _ in k) == int(i == j)
    assert k[0][1][0]*k[1][1][0]+k[0][1][2]*k[1][1][2] != 0
    n, r, b, cross = 2+t*t, F(0), F(0), F(0)
    for u, v, y, z in k:
        a0, b0, c0, _ = v
        # sqrt(2) times the two readouts on the column v
        left = 2*a0
        right = y*(a0+z*c0)
        assert left == right
        n += u*y**2*sum(x*x for x in v)
        r += u*y*(a0*a0+b0*b0+t*c0*c0)
        b += u*right**2/2
        cross += u*left*right/2
    assert b == cross == 2
    cost = s*n-4*r-d*(2+b+2*cross)
    assert cost < -F(1, 3000)
    print("Frame cost", cost)
    # An independent calculation uses a common denominator in q and p.
    def pair(h):
        return 4*s*(1+h*h)-8*(1+t*h*h)*(1+h)
    m = (p*p-q*q)*(1+p)**2*(1+q)**2
    assert m*cost == (m*(s*(2+2*t*t)-4*t-8*d)
                      +(p*p-1)*pair(q)*(1+p)**2+(1-q*q)*pair(p)*(1+q)**2)


if __name__ == "__main__":
    verify()
