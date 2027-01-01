"""Finite checks of the strict gain, projection gaps and sample root lists. Standard library only."""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise
from random import Random

counts = Counter()


def require(condition):
    if not condition:
        raise ArithmeticError("failed finite check")


def profiles():
    # Integer numerators with denominator 2*l. Include both endpoints.
    for l in range(2, 241):
        for c in range(l):
            gain = sum(max(0, 2 * c - (j - 1)) for j in range(c + 1, l + 1))
            # Mean gain minus its integral is at most 1/(2l).
            integral4 = c * c if 2 * c <= l else (l - c) * (3 * c - l)
            require(0 <= 2 * gain - integral4 <= l)
            require(4 * l * l - 12 * integral4 >= (3 * c - 2 * l) ** 2)
            require(3 * integral4 <= l * l)
            require((3 * integral4 == l * l) == (3 * c == 2 * l))
            # The g-cap gain over ordinary beta is never positive.
            head_slack = 0
            for j in range((l + 3) // 4, l // 2 + 1):
                v = c if j > c else c - l
                slack = j - 1 - max(v, 0)
                require(slack >= 0)
                head_slack += slack
            require(32 * head_slack >= l * l - 64 * l)
            counts["profile_vertices"] += 1
    # Normalized labels at equal spacing either side of the head boundary.
    # Same common denominator for c/l deviations and depth.
    for n in range(3, 70):
        for p in range(1, n):
            a = F(p, n)
            h = F(1, 3) - min(a, 1 - a) / 32
            t = F(1, 3) + min(a, 1 - a) / 32

            def head(s, a=a, h=h):
                return h + s * (-F(1, 3) - h) + min(a, s)

            def tail(s, a=a, t=t):
                return t + s * (F(2, 3) - t) - min(a, s)

            H = max(head(s) for s in [0, a, 1])
            T = max(tail(s) for s in [0, a, 1])
            require(H - h == a * (F(2, 3) - h))
            require(F(2, 3) - T == min(a, F(2, 3) - t))
            require(H + T < h + F(2, 3))
            counts["contact_clamps"] += 1


def positions():
    # Normalized d=64, tau=1/8. Test simultaneous clipping at every site.
    for b in range(8, 57):
        for t in range(65, 69):
            require(t > b)
            for y in list(range(64, 100)) + [150, 256, 4096]:
                require(max(abs(y - t), 1) <= abs(y - b))
                counts["nonisolated_logs"] += 1
        for a in (80, 128, 192, 1024, 4096):
            for t in (64 + (a - 64) // 8, (a + 64) // 2, a - (a - 64) // 8):
                require(t > b and 8 * (t - 64) >= a - 64)
                require(abs(a - t) * 8 >= a - 64)
                for y in (a, a + 1, 2 * a, 512 * a):
                    require(y - b > y - t > 0)
                    require(16 * (y - t) >= y - b or a < 128)
                    counts["isolated_logs"] += 1


def grouped():
    # Use lists with repeated endpoints and a cluster at 1-1/q.
    rng = Random(112415)
    for _ in range(250):
        k, l, q = rng.randint(6, 50), rng.randint(2, 6), rng.randint(3, 21)
        n = k * q + rng.randrange(k)
        sites = sorted(
            rng.choice([-q, -q, q, q, q - 1, 0, rng.randint(-q, q)]) for _ in range(n)
        )
        deg = [(i + 1) * n // k - i * n // k for i in range(k)]
        groups = [sum(deg[i : i + l]) for i in range(0, k, l)]

        def visit(labels, roots, l=l, q=q, k=k, sites=sites):
            if len(labels) > 1:
                m = len(labels) // 2
                a = sum(labels[:m])
                D = len(roots)
                left = []
                right = []
                for i, x in enumerate(roots):
                    (left if (i + 1) * a // D > i * a // D else right).append(x)
                require(len(left) == a)
                visit(labels[:m], left)
                visit(labels[m:], right)
                return
            if len(roots) < l * q:
                return
            # Prefix range over every possible interval by subtraction.
            z = Counter(sites)
            w = Counter(roots)
            u = [0]
            for t in sorted(z):
                u.append(u[-1] + k * w[t] - l * z[t])
            require(max(u) - min(u) <= 6 * k)
            # Exact smoothed-kernel variation bound at the two ends and 0.
            for x in (-q, 0, q):
                vals = [1 + q**4 * (x - t) ** 2 for t in sorted(z)]
                M = max(vals)
                m = min(vals)
                require(M <= 1 + 4 * q**6 and m >= 1)
                require(
                    sum(x < y for x, y in pairwise(vals))
                    == len(vals) - 1 - vals.index(m)
                    or x == 0
                )
                steps = [1 if y > x else -1 for x, y in pairwise(vals) if x != y]
                require(sorted(steps) == steps)
                counts["grouped_kernel_checks"] += 1

        visit(groups, sites)


def actual_examples():
    # Symmetric subpower positions of x^(2 N^2 2^N) (1-x^2)^((2N+1) 2^N).
    # Exact stationary maximum at N/(N+1) on the positive half.
    for N in (4, 5, 10, 20, 40, 81, 160, 319, 640, 1279):
        d = F(1, N + 1)
        x = 1 - d
        M = N * N * (1 << N)
        m = (2 * N + 1) * (1 << N)
        require(M * (1 - x * x) == m * x * x)
        require(m >= (M + m) * d)
        for s in (3 * d / 4, d, 2 * d, 1, 2):
            require(s - d / 8 - abs(s - d) >= 3 * d / 8)
            counts["central_endpoint_averages"] += 1
        # Moving an endpoint root against 0 has log change difference
        # log(2N+1) exactly across the two equal maxima.
        require((1 + x) / (1 - x) == 2 * N + 1)
    # u=(x+1)/2. For u^t [(1+B)u-B] equal peaks follow from f(B)=0.
    # Raise to 2^t to make the physical gap subpower. Source distance b*d.
    for t in [2, 3, 4, 5, 8, 10, 16, 23, 40, 64, 91, 120, 200, 256, 512, 1024]:

        def f(B, t=t):
            return B ** (t + 1) * t**t - (B + 1) ** t * (t + 1) ** (t + 1)

        lo, hi = t + 1, 8 * (t + 1)
        require(f(lo) < 0 < f(hi))
        # B^(t+1)/(B+1)^t is increasing. The root lies at b=(t+1)/(t+B+1).
        require(F(t + 1, t + hi + 1) == F(1, 9))
        require(F(t + 1, t + lo + 1) == F(1, 2))
        for B in (lo, hi):
            a = F(t * B, (t + 1) * (1 + B))
            require(t * ((1 + B) * a - B) + (1 + B) * a == 0)
            require((1 - F(B, 1 + B)) / (1 - a) == F(t + 1, t + B + 1))
            require(
                abs(a**t * ((1 + B) * a - B))
                == F(B ** (t + 1) * t**t, (B + 1) ** t * (t + 1) ** (t + 1))
            )
            counts["isolated_family_identities"] += 1


if __name__ == "__main__":
    profiles()
    positions()
    grouped()
    actual_examples()
    for name, n in sorted(counts.items()):
        print(name, n)
