"""Finite controls for Conditional mutual information for Wilson block fields.

Run with python3 -B collar_information_check.py. No external dependencies.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, log
from random import Random


def subs(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask


def convolution(v, w):
    return [v[0] * w[i] + sum(v[j] * w[i ^ j] for j in subs(i))
            for i in range(len(v))]


def partitions(k):
    z = [F(1)]
    for i in range(1, len(k)):
        z.append(sum(k[j] * z[i ^ j] for j in subs(i) if j & (i & -i)))
    return z


def cumulants(g):
    k = [F(0)]
    for i in range(1, len(g)):
        k.append(g[i] - sum(k[j] * g[i ^ j] for j in subs(i)
                            if j != i and j & (i & -i)))
    return k


def check_signed_gas():
    count = 0
    for n in range(3, 9):
        full = (1 << n) - 1
        # Signed interval polymers with two endpoint-dependent coefficients.
        # In a real application each K can itself be a signed sum.
        def cells(a, c):
            k = [F(0)] * (full + 1)
            for first in range(n):
                for last in range(first, min(first + 3, n)):
                    j = (1 << (last + 1)) - (1 << first)
                    k[j] = (F(2 + first, 7) if first == last
                            else F((-1)**(first + last), 503))
                    if not first:
                        k[j] *= F(3 + a, 5) if first == last else F(2 + a, 3)
                    if last == n - 1:
                        k[j] *= F(8 - c, 11) if first == last else F(3 - c, 4)
            return partitions(k)
        g00, g01, g10, g11 = [cells(i, j) for i, j in product(range(2), repeat=2)]
        p = [x * y for x, y in zip(g00, g11)]
        q = [x * y for x, y in zip(g01, g10)]
        assert min(p + q) > 0
        kp, kq = cumulants(p), cumulants(q)
        delta = [x - y for x, y in zip(kp, kq)]
        assert partitions(kp) == p and partitions(kq) == q
        assert kp != [x + y for x, y in zip(cumulants(g00), cumulants(g11))]
        assert convolution(partitions(delta), q) == p
        assert convolution(partitions([-v for v in delta]), p) == q
        assert delta[full] != 0
        for i in range(full + 1):
            if (not (i & 1)) or (not (i & (1 << (n - 1)))):
                assert not delta[i]  # no bridge
            cost = sum(abs(delta[j]) * max(p[i ^ j]/p[i], q[i ^ j]/q[i])
                       for j in subs(i))
            # For disjoint groups, use worst one-component or one-subset ratio
            # uniform over further removals. A ratio at just i need not suffice.
            kappa = max([0.0] + [
                log(float(v[d ^ (1 << j)] / v[d]))
                for v in (p, q) for d in subs(i) for j in range(n) if d & (1 << j)
            ])
            price = sum(float(abs(delta[j])) * exp(kappa * j.bit_count())
                        for j in subs(i))
            assert price + 1e-15 >= float(cost)
            assert abs(log(float(p[i] / q[i]))) <= price + 1e-14
            count += 1
    print(f"Signed partition convolution and log comparison passed on {count} subsets")


def check_information():
    # Random positive joint laws. The signed cross log equals twice the
    # sum of the forward and reverse KL divergences.
    rng = Random(497)
    for _ in range(75):
        m, n = rng.randrange(2, 7), rng.randrange(2, 7)
        p = {(i, j): rng.random() ** 3 + 0.0001 for i in range(m) for j in range(n)}
        z = sum(p.values())
        p = {x: y/z for x, y in p.items()}
        a = [sum(p[i, j] for j in range(n)) for i in range(m)]
        c = [sum(p[i, j] for i in range(m)) for j in range(n)]
        q = {(i, j): a[i]*c[j] for i, j in p}
        kl = sum((p[x] - q[x]) * log(p[x]/q[x]) for x in p)
        cross = sum(p[i, j] * p[k, l] * log(p[i, j] * p[k, l] / p[i, l] / p[k, j])
                    for i, j in p for k, l in p)
        assert abs(cross - 2 * kl) < 1e-12
    print("75 conditional log-ratio identities passed")


def check_oriented_variation():
    # Conditional replica pair, with the joint law tilted on C only.
    # Use exact arithmetic, including a tilt having zeros.
    rng = Random(661)
    tested = 0
    for csize in (2,3,4):
        for trial in range(16):
            vals = list(product(range(3),range(csize)))
            wt = [rng.randint(0,6) for _ in range(csize)]
            wt[0] += 1
            base = {t:F(rng.randint(1,80)) for t in vals}
            z = sum(base[i,j]*wt[j] for i,j in vals)
            p = {(i,j):base[i,j]*wt[j]/z for i,j in vals}
            pa = [sum(p[i,j] for j in range(csize)) for i in range(3)]
            pc = [sum(p[i,j] for i in range(3)) for j in range(csize)]
            total_variation = sum(abs(p[i,j] - pa[i]*pc[j]) for i,j in vals)/2
            cross = positive = swapped = F(0)
            for (i,j),(k,l) in product(vals,repeat=2):
                old,new = p[i,j]*p[k,l],p[i,l]*p[k,j]
                q = base[i,l]*base[k,j]/(base[i,j]*base[k,l])
                assert new == q*old
                cross += abs(old-new)/2
                positive += old*max(0,1-q)
                swapped += old*max(0,1-1/q)
            assert positive == cross >= total_variation
            # The incorrect orientation generally gives a different cost.
            if positive:
                assert swapped != positive
            # Prediction inequality at p=4 for a signed function of C.
            x = [F(rng.randint(-5,8)) for _ in range(csize)]
            mean = sum(x[j]*pc[j] for j in range(csize))
            fourth = sum(x[j]**4*pc[j] for j in range(csize))
            resid = sum(pa[i]*(sum(x[j]*p[i,j] for j in range(csize))/pa[i]-mean)**2
                        for i in range(3))
            assert resid**2 <= 16*fourth*total_variation
            tested += 1
    print(f"Oriented replica and fourth-moment prediction checks passed on {tested} tilted laws")


def check_randomized_cancellation():
    # The replacement may be selected using either replica. It changes
    # only the first coordinate of a fixed field, with the others retained.
    # Every selected kernel has density <=2 against the uniform reference.
    rng = Random(1838)
    vals = list(product(range(4),range(3)))
    tested = 0
    for _ in range(32):
        raw = {t:F(rng.randint(1,200)) for t in vals}
        z = sum(raw.values())
        p = {t:v/z for t,v in raw.items()}
        total = F(0)
        for old, other in product(vals,repeat=2):
            x,y = old
            a,b = other
            event = (x+a+2*y+b)%3 != 2
            if not event:
                continue
            chosen = (x+2*a+y+b)%4
            for new in (chosen, (chosen+1)%4):
                total += p[old]*p[other]*F(1,2)*p[new,y]/p[old]
        assert total <= 2
        tested += 1
    print(f"Field-dependent randomized cancellation passed for {tested} finite laws")


def check_augmented_walk():
    # Abstract one-dimensional geometry. Original components of lengths k,l
    # can witness reads up to those distances from either extremity.
    # A retained singleton costs one box, two nonincident components
    # account for the rest. If the augmented walk is sparse, the unaugmented
    # cover must pay for a fixed fraction of the crossing.
    tests = misses = 0
    for k,l,d in product(range(1,16),range(1,16),range(1,80)):
        plain = d > 4
        augmented = d > 4*(1+k+l)
        cover = max(0,d-k-l-1)
        if augmented:
            assert 4*cover >= 3*d
        if plain and not cover:
            misses += 1
        tests += 1
    assert misses > 0
    print(f"Augmented walks passed {tests} checks. Unaugmented sparsity missed {misses} zero-cover cases.")


def check_crossed_hellinger():
    # W over A,J,C. Haar is uniform. For every subset of internal links,
    # test the conditional Cauchy squares, including tilts with zeros.
    rng = Random(8271)
    points = list(product((0,1),repeat=3))
    tests = 0
    losses = 0
    for _ in range(12):
        raw = {v:F(rng.randrange(1,25)**2) for v in points}
        W = {v:8*w/sum(raw.values()) for v,w in raw.items()}
        for mask in range(8):
            def same(x,y):
                return all(mask & (1<<k) or x[k]==y[k] for k in range(3))
            bar = {v:sum(W[u] for u in points if same(v,u)) / 2**mask.bit_count()
                   for v in points}
            for tilt in ((1,1),(0,1),(F(1,5),F(3,5))):
                D,Db = {},{}
                for j in (0,1):
                    D[j] = sum(W[a,j,c]*tilt[c] for a,c in product((0,1),repeat=2))/4
                    Db[j] = sum(bar[a,j,c]*tilt[c] for a,c in product((0,1),repeat=2))/4
                    l2,r2 = F(0),F(0)
                    for x,y,c,d in product((0,1),repeat=4):
                        l2 += W[x,j,c]*W[y,j,d]*tilt[c]*tilt[d]/16
                        r2 += bar[x,j,d]*bar[y,j,c]*tilt[c]*tilt[d]/16
                    assert (l2,r2) == (D[j]**2,Db[j]**2)
                w,wb = sum(D.values())/2,sum(Db.values())/2
                if not (mask & 4) or tilt[0] == tilt[1]:
                    assert wb == w
                else:
                    losses += wb > w
                assert wb <= 1
                tests += 1
    assert losses > 0
    # A tilt on a removed link can in fact require a normalization loss.
    # Set W(C=1)=1/8 and tilt by 1_{C=1}; the Haar average is 1.
    assert F(1, F(1,8)) == 8
    print(f"Crossed conditional Hellinger squares passed on {tests} masks and tilts; {losses} loss controls")


def check_fractional_power():
    # The interpolation uses gamma=1/(2(1-lambda)). Check both the
    # deterministic and square-root factors with exact rational exponents.
    for k in range(3,40):
        lam = F(1,k)
        gamma = F(1,2*(1-lam))
        assert 0 < gamma < 1 and gamma*(1-lam) == F(1,2)
        assert 12*gamma - 2 >= 4
        for log_cross in (F(-7),F(0),F(11)):
            assert gamma*(lam*log_cross-max(0,log_cross)) <= -log_cross/2
    print("37 fractional-power choices passed, including the empty term on winding events")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_signed_gas()
    check_information()
    check_oriented_variation()
    check_randomized_cancellation()
    check_augmented_walk()
    check_crossed_hellinger()
    check_fractional_power()
