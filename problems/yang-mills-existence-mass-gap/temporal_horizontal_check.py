"""Exact angular bridge checks. Fractions only, no Wilson sampling."""
from fractions import Fraction as Q

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def scale(t, x):
    return tuple(t*v for v in x)

def add(a, b):
    return tuple(x+y for x, y in zip(a, b))

def mean(values, probs):
    return tuple(sum(w * a for w, a in zip(probs, arr)) for arr in zip(*values))

def check():
    counts = dict(horizontal=0, angular=0, checkerboard=0, missing_odd=0)
    for n in range(2, 10):
        u = [Q(j, n) for j in range(1-n, n)]
        for power in range(3):
            v = [(1+t*t)**power for t in u]
            probs = [w/sum(v) for w in v]
            s = dot(probs, [t*t for t in u])
            k = dot(probs, [t**4 for t in u])
            assert 0 < s < 1 and s*s < k < s
            for m in (2, 4, 7, 13, 50, 150):
                a = Q(1, m)
                c, q = (1-a*a)/(1+a*a), 2*a/(1+a*a)
                assert c*c+q*q == 1
                # For every one of 3 H^3 links multiply by the checkerboard
                # difference. Its squared norm over the links is 12.
                L = (Q(0), c)
                D = (-q, Q(0))
                for f in range(4):
                    p = [scale((1+z)**f, (Q(1), z*q/c)) for z in u]
                    for z, P in zip(u, p):
                        assert dot(P, add(L, scale(z, D))) == 0
                        counts["horizontal"] += 1
                    M = mean(p, probs)
                    B = mean([scale(z, P) for z, P in zip(u, p)], probs)
                    centered = [add(P, scale(-1, M)) for P in p]
                    J = 12 * (dot(probs, [dot(y, y) for y in centered])-dot(B,B))
                    V = 12 * dot(probs, [(1+z)/2 * dot(P, add(L,D))
                                         for z, P in zip(u,p)])
                    odd = [scale(-(1-s)*z/(2*s),L) for z in u]
                    even = [scale((s-z*z)/(2*s),D) for z in u]
                    rhs = 12 * dot(probs,[dot(add(x,y),P) for x,y,P in zip(odd,even,centered)])
                    assert V == rhs
                    penalty = 12*((1-s)/(4*s)*dot(L,L)+(k-s*s)/(4*s*s)*dot(D,D))
                    assert V*V <= J*penalty and penalty <= 3*(1-s)/s
                    counts["angular"] += 1
                    counts["missing_odd"] += V != 12*dot(probs, [dot(y,P) for y,P in zip(even,centered)])
                    if f == 0:
                        assert J == 12*s*(1-s)*q*q/(c*c)
                        assert V == -6*(1-s)*q
                        assert V*V/J == 3*(1-s)/s*c*c
                        counts["checkerboard"] += 1
    assert counts["missing_odd"] > 0
    print(counts)

if __name__ == "__main__":
    check()
