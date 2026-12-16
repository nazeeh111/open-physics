"""Crossings and information in diagonal bands. Independent finite tests."""
from functools import lru_cache
from itertools import product
from math import fsum, log, isqrt
from random import Random


def information():
    rng = Random(411)
    correct = rejected = 0
    for k in range(2, 6):
        states = list(product((0, 1), repeat=2*k))
        for j in range(25):
            if j == 0:
                law = {v: 1 for v in states if len(set(v)) == 1}
            elif j == 1:
                # Independent per-band shared bits.
                law = {v: 1 for v in states if v[:k] == v[k:]}
            elif j == 2:
                # The paired bits are in different bands.
                law = {v: 1 for v in states if v[:k] == v[k+1:]+v[k:k+1]}
            else:
                law = {v: rng.randint(1, 30) for v in states}
            norm = sum(law.values())

            @lru_cache(None)
            def h(idx):
                w = {}
                for v, n in law.items():
                    bits = tuple(v[i] for i in idx)
                    w[bits] = w.get(bits, 0)+n
                return fsum(-n/norm*log(n/norm) for n in w.values())

            def mi(x, y):
                return h(x)+h(y)-h(x+y)

            def tc(x):
                return fsum(h(z) for z in x)-h(sum(x, ()))

            hh = [(i,) for i in range(k)]
            vv = [(k+i,) for i in range(k)]
            both = [x+y for x, y in zip(hh, vv)]
            cross = mi(sum(hh, ()), sum(vv, ()))
            same = fsum(mi(x, y) for x, y in zip(hh, vv))
            assert abs(tc(both)-tc(hh)-tc(vv)-cross+same) < 1.e-11
            old = tc(hh)+tc(vv)+same-cross
            rejected += abs(tc(both)-old) > 1.e-10
            if j == 0:
                assert abs(tc(both)-(k-1)*log(2)) < 1.e-11
                assert abs(old-3*(k-1)*log(2)) < 1.e-11
            # The chain-rule upper bound on a wall-protected list against
            # all the other records, including the preceding list members.
            joined = sum(vv, ())
            protected = fsum(mi(a, sum(hh[:i], ())+joined) for i, a in enumerate(hh))
            assert abs(protected-cross-tc(hh)) < 1.e-11
            # Family conditional TC against a first representative.
            rest = hh[1:]
            r = hh[0]
            ctc = fsum(h(x+r)-h(r) for x in rest)-h(sum(rest, ())+r)+h(r)
            assert abs(tc(rest)-fsum(mi(x, r) for x in rest)
                       +mi(sum(rest, ()), r)-ctc) < 1.e-11
            correct += 1
    assert rejected == correct-4  # independent paired bits give zero correction
    return correct, rejected


def geometry():
    # All coordinates below are in 1/Q_N steps. No assumption that the
    # ideal centers or interval endpoints are on the retained grid.
    tested = pieces = touch = zero_cut = wrapped = 0
    for j0, k, q in [(9, 3, 9), (9, 9, 27), (21, 5, 3), (15, 7, 15),
                     (15, 11, 1), (21, 15, 1), (9, 25, 3)]:
        qn = j0*k*q
        for a in (0, 1, 3, 7):
            P = 4*((512*j0*k)**2+a)
            n = 32*k
            s = P*qn//j0
            assert s % (4*k) == 0
            d = isqrt(P)*qn
            radius = 4*qn   # physical 4-step neighborhoods
            assert s > 16*d*n
            # Work in units 1/(2n) of the cutoff spacing for exact halves.
            scale = 2*n
            s *= scale
            delta = s//n
            d *= scale
            radius *= scale
            retained = scale*qn//j0
            assert delta % 2 == 0

            def rounded(t):
                return (t + retained//2)//retained*retained

            def dist(x, y):
                z = (x-y) % s
                return min(z, s-z)

            for j in range(k):
                tested += 1
                qj = j*s//k
                horizontal = vertical = 0
                for i in range(n):
                    left = i*delta
                    u = (qj-left-delta//2) % s
                    # A horizontal record occupies inner x coordinates.
                    if dist(u, 0) > 2*delta:
                        horizontal += 1
                        z = rounded(u)
                        lo = rounded(left+4*d)-radius
                        hi = rounded(left+delta-4*d)+radius
                        assert left+3*d < lo < hi < left+delta-3*d
                        assert dist(z, 0)-radius > delta
                        assert max(dist(z+lo, qj), dist(z+hi, qj))+radius < s//(4*k)
                        pieces += 1
                    x = rounded(left)
                    # Contact with the 2-delta omission threshold.
                    if dist(left, 0) == 2*delta:
                        touch += 1
                    if dist(left, 0) > 2*delta:
                        vertical += 1
                        v = (qj-left) % s
                        lo = rounded(v-delta//2+4*d)-radius
                        hi = rounded(v+delta//2-4*d)+radius
                        assert left-d < x-radius < x+radius < left+d
                        assert dist(x, 0)-radius > delta
                        assert v-delta//2+3*d < lo < hi < v+delta//2-3*d
                        assert max(dist(x+lo, qj), dist(x+hi, qj))+radius < s//(4*k)
                        wrapped += lo < 0 or hi >= s
                        pieces += 1
                    # Rounded endpoints of the interlacing slabs. This
                    # includes both copies of each periodic cut.
                    vhi = rounded(left+d)
                    hlo = rounded(left+2*d)
                    hhi = rounded(left+delta-2*d)
                    vlo = rounded(left+delta-d)
                    assert hlo-vhi > d//2 and vlo-hhi > d//2
                    assert 0 < hhi-hlo < s//2
                    zero_cut += (i == n-1)
                assert n-horizontal == 4 and n-vertical == 5
    assert wrapped > 0 and touch == 2*tested and zero_cut == tested
    return tested, pieces, touch, wrapped, zero_cut


if __name__ == "__main__":
    print("entropy identities and rejected sign reversals", information())
    print("bands, pieces, threshold contacts, wraps, circular cuts", geometry())
