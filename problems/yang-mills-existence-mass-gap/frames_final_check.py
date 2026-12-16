"""Integer tests of the duration mismatch and rounded annuli."""
from itertools import product


def main():
    n = dict(taper=0, kinetic=0, rejected=0, annulus=0, disjoint=0)
    for r in range(1,257):
        assert sum((max(r-t,0)-max(r-t-1,0))**2 for t in range(r+1)) == r
        n["kinetic"] += 1
        for s in (r,r+1,r+2,8*r):
            values = [r*max(s-t,0)-s*max(r-t,0) for t in range(s+1)]
            if s > r+2:
                n["rejected"] += max(values) > 2*s
            else:
                assert min(values) >= 0 and max(values) <= 2*s
                assert sum(x*x for x in values) <= 12*r*s*s
                n["taper"] += len(values)
    # Coordinates in eighths permit all tie cases for grid rounding.
    for x,y in product(range(8),repeat=2):
        for r in (8,9,13,17,24,45,96):
            s = r + 8*37
            previous = None
            for a in range(r+16,s-8,24):
                sides = tuple((t+sign*a+4)//8 for t in (x,y) for sign in (-1,1))
                lo,hi,bot,top = sides
                offsets = x-8*lo,8*hi-x,y-8*bot,8*top-y
                assert all(r < d < s and abs(d-a) <= 4 for d in offsets)
                assert 2*((hi-lo)+(top-bot))*8 <= 12*a
                n["annulus"] += 1
                if previous is not None:
                    L,R,B,T = previous
                    assert lo < L < R < hi and bot < B < T < top
                    n["disjoint"] += 1
                previous = sides
    assert n["rejected"]>0
    print(n)


if __name__ == "__main__":
    main()
