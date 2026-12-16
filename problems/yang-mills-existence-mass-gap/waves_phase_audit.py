"""Exact controls for the selected diagonal and the inverse moment."""
from fractions import Fraction as F
from itertools import product

def phase(p):
    delta = p*p/32
    selected = norm2 = pair = plain = F(0)
    for z, x, y in product((0,1),(-1,1),(-1,1)):
        w = (p if z else 1-p)*(1 + F(z*x*y,2))/4
        g = (1-delta if z else delta)
        norm2 += w*g*g*x*x/p
        pair += w*g*g*x*y/p
        selected += w*z*x*y/p
        plain += w*g*g*x*y
    assert selected == F(1,2)
    assert abs(pair-selected) < delta
    assert norm2 <= 1 + p and plain == p*pair

if __name__ == "__main__":
    for j in range(1,65):
        phase(F(1,2**j))
    assert sum(a*b for a,b in product((-1,1),repeat=2)) == 0
    assert sum(a*a for a in (-1,1)) == 2
    for j in range(1,40):
        s, w = F(1,j), F(1,j*j)
        assert 0 < w < 2*s
        assert (s*s+w*w)**(-4) >= F(j**8,16)
    print("64 rare-label and 39 threshold controls passed")

    n = 0
    for axis in range(4):
        neighbors = []
        for t in range(4):
            if t == axis:
                continue
            for d in (-1,1):
                neighbors.append((axis, tuple(d*int(k==t) for k in range(4))))
                for s in (-1,1):
                    neighbors.append((t, tuple(F(d*int(k==t)+s*int(k==axis),2) for k in range(4))))
        assert len(set(neighbors)) == 18
        for i,k in product(range(4),repeat=2):
            assert sum(v[i]*v[k] for _,v in neighbors) == 3*int(i==k)
        assert sum(max(abs(v) for v in y)**2 for _,y in neighbors) == 9
        for axis_d in range(1,5):
            for grad in product((-1,0,1), repeat=4):
                if not any(grad):
                    continue
                a = axis_d*sum(abs(v) for v in grad)
                g = [F(v,a) for v in grad]
                for _,y in neighbors:
                    assert sum(u*v for u,v in zip(g,y))**2 <= sum(abs(u)*v*v for u,v in zip(g,y))
                    n += 1
    print(n, "squared derivative convexity checks passed")
