"""Exact controls for the adaptive pressure and compact-winding amendments."""
from collections import defaultdict
from random import Random


def cubic_check():
    rng = Random(260315)
    failures = 0
    ncases = 0
    for dim in (2, 3, 6, 11):
        for _ in range(100):
            x = [rng.randrange(-5, 6) for _ in range(dim)]
            y = [rng.randrange(-5, 6) for _ in range(dim)]
            d = [u-v for u,v in zip(x,y)]
            cubic = [([rng.randrange(dim) for _ in range(3)], rng.randrange(-3, 4))
                     for _ in range(3*dim)]
            def val(a):
                return sum(c*a[i]*a[j]*a[k] for (i,j,k),c in cubic)
            def grad(a):
                return sum(c*(d[i]*a[j]*a[k]+a[i]*d[j]*a[k]+a[i]*a[j]*d[k])
                           for (i,j,k),c in cubic)
            target = 2*(val(x)-val(y))
            assert target == grad(x)+grad(y)-val(d)
            failures += target != grad(x)+grad(y)
            ncases += 1
    assert failures > 350
    print(ncases, "cubic identities,", failures, "rejected missing terms")


def winding_check():
    # Unnormalized positive step counts. The spatial multiplier c includes
    # the long axes and pauses. For displacement k>0 the coefficient of
    # -log(1-t(c+z+1/z)) at z^k is r(t)^k/k where r=t(1+c r+r^2).
    n = 38
    checks = failures = 0
    for c in (0, 2, 5, 8, 14):
        counts = [{0:1}]
        r = [0]*(n+1)
        for j in range(1, n+1):
            row = defaultdict(int)
            for k,a in counts[-1].items():
                row[k] += c*a
                row[k-1] += a
                row[k+1] += a
            counts.append(row)
            r[j] = (j==1)+c*r[j-1]+sum(r[a]*r[j-1-a] for a in range(j))
        power = [1]+[0]*n
        for k in range(1, n+1):
            power = [sum(power[i]*r[j-i] for i in range(j+1))
                     for j in range(n+1)]
            for j in range(k, n+1):
                a = counts[j][k]
                assert counts[j][-k] == a
                assert k*a == j*power[j]
                assert k*(counts[j][k]+counts[j][-k]) == 2*j*power[j]
                failures += k*a != 2*j*power[j]
                checks += 1
    assert failures >= 3000
    print(checks, "winding identities,", failures, "rejected missing signs")


def boxes():
    def halves(m):
        return (m//2,m-m//2)
    checks = 0
    for h in (2,4,8,16,32,64,128):
        for R in range(1, 2*h+2):
            u = h
            cells = set(range(h,2*h+1)) if R >= h else {R}
            while u >= 1:
                r = min(u,R)
                assert min(cells) >= r and max(cells) <= 2*r
                checks += len(cells)
                if u == 1:
                    break
                cells = {v for m in cells for v in (halves(m) if m >= u else (m,))}
                u //= 2
    print(checks, "admissible compact side lengths")


if __name__ == '__main__':
    cubic_check()
    winding_check()
    boxes()
