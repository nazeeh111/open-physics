"""Projected kernel exponent and non-divisible spatial-period checks."""
from collections import Counter
from fractions import Fraction


def normalization():
    checked = 0
    for H in range(4, 44):
        n = H**3
        D = 3*n
        h = n-1-D
        assert h < 0
        assert -D+n == h+1
        assert 2*h-h == h
        assert (2*h-h)-(2*h-h) == 0
        assert (-D)-(-D+n) == -n
        checked += 1
    return checked


def test_parents():
    tested = 0
    errors = 0
    for q in (2,4,8,16,32):
        for H in (5*q+1, 5*q+3, 6*q):
            def canonical(x,a):
                k, v = divmod(x,H)
                return v,(a-k*H) % q
            r = 1
            while r < q:
                wrong = Counter()
                target = Counter()
                source = [(x,a) for x in range(H) for a in range(q)
                          if (x-a) % r == 0]
                for x,a in source:
                    choices = ((x, 1),) if (x-a)%(2*r)==0 else (
                        (x-r,Fraction(1,2)),(x+r,Fraction(1,2)))
                    for y,w in choices:
                        target[canonical(y,a)] += w
                        wrong[(y%H,a)] += w
                assert len(target) * 2 == len(source)
                assert set(target.values()) == {2}
                assert all((y-a)%(2*r)==0 for y,a in target)
                errors += (target!=wrong)
                tested += 1
                r *= 2
    assert errors > 0
    return tested, errors


def test_brackets():
    tested = 0
    for q in (2,4,8,16,32):
        H = 4*q+1
        for x in range(H):
            all_used = set()
            for a in range(q):
                nodes = {x,x+1}
                r = 1
                while r<q:
                    nxt = set()
                    for z in nodes:
                        if (z-a)%(2*r):
                            nxt.update((z-r,z+r))
                        else:
                            nxt.add(z)
                    nodes = nxt
                    r *= 2
                assert len(nodes) <= 2
                ids = {z%H for z in nodes}
                assert not all_used.intersection(ids)
                all_used.update(ids)
                tested += 1
    return tested


if __name__ == "__main__":
    print("normalization:",normalization())
    print("parent rows and wrong-wrap detections:",*test_parents())
    print("joint seed brackets:",test_brackets())
