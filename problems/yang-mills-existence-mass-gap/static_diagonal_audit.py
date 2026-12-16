"""Finite conventions and geometry for the static-surface proof."""
from fractions import Fraction as F
from itertools import product


def projection(t, x, p, sign):
    return (t + sign*x) % p


def clearance(points, p):
    return min((projection(*a,p,sign)-projection(*b,p,sign)) % p
               for i,a in enumerate(points) for j,b in enumerate(points)
               for sign in (-1,1) if i != j)


def moved_rectangle():
    count = 0
    for p in (120, 240, 480):
        orig = [(0,0), (p//2,0), (0,p//3), (p//2,p//3)]
        assert clearance(orig,p) == p//6
        bad = [(0,0), (p//2,0), (0,p//2), (p//2,p//2)]
        assert clearance(bad,p) == 0
        for dirs in product((-1,0,1), repeat=4):
            a = orig.copy()
            for i, d in enumerate(dirs):
                t, x = a[i]
                a[i] = (t+d,x+d)
                assert clearance(a,p) >= p//6-4
                a[i] = (t+2*d,x)
                assert clearance(a,p) >= p//6-4
                count += 1
    return count


def weighted_square():
    count = 0
    for b, w in product(range(3, 20), range(1, 3)):
        p = 24
        g, h = b-w, p-b-w
        assert g+h+2*w == p
        for k in range(1, 30):
            c = [[k+1, -3],[7, 2*k]]
            left = sum(F(c[i][j]**2,2**(g*j+h*i))
                       for i,j in product((0,1),repeat=2))
            assert left >= F(sum(x*x for row in c for x in row),2**(2*p))
            count += 1
    return count


def central():
    count = 0
    for p,h,r in product((24,48,96), range(6), range(8)):
        if not r+2*h < p//4:
            continue
        for u,v in product(range(-h,h+1),repeat=2):
            points = [(u,p//4),(p//2+v,p//4),(0,0),(p//2,0)]
            assert clearance(points,p) >= p//4-2*h
            for a in points[:2]:
                for b in points[2:]:
                    for sign in (-1,1):
                        assert (projection(*a,p,sign)-projection(*b,p,sign))%p > r+h
            count += 1
    return count


if __name__ == "__main__":
    print("Rectangle moves", moved_rectangle())
    print("Weighted losses", weighted_square())
    print("Slab crossings", central())
