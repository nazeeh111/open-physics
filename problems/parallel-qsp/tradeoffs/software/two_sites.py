"""Integer checks of the candidate two-site family on its original grid.

The objective is encoded by exponents of B, which satisfies B^(D-r)
= (D/r)^r. For a bin of size q with j exceptional roots, the ratio
of its right maximum to its left endpoint value is

    B^q * j^j (q-j)^(q-j) / ((1+B)^j q^q).

Check B^q <= 2q after raising to D-r. Replace 1+B by 2 for an upper bound.
Thus no root evaluations or logs enter the tests below.
"""
from math import comb


def check(cond):
    if not cond:
        raise ArithmeticError("two-site check failed")


def left_peak(n, j):
    num = j**j * (n-j)**(n-j)
    den = (1 << j) * n**n
    return 2*n*num <= den


def check_grid():
    total, runs = 0, 0
    for k in range(2, 13):
        for q in range(1, 101):
            r, D = k//2, k*q
            # The full peak has a simpler bound after cancellation
            # of (r/D)^r against B^(D-r).
            # The remaining (B/(1+B))^r cannot be larger than one.
            check(0 < r < D and (D-r)**(D-r) <= D**(D-r))
            check(D**(q*r) <= r**(q*r) * (2*q)**(D-r))
            cost = [q]
            for j in range(1, min(q, r)+1):
                check(left_peak(q, j))
                cost.append(0)
            # Coefficients and minimum weights for k copies of
            # sum_j y^j t^cost[j], truncated after y^r.
            ways, best = [1], [0]
            for _ in range(k):
                freq = [0]*(r+1)
                opt = [D+1]*(r+1)
                for s, count in enumerate(ways):
                    if count:
                        for j, c in enumerate(cost[:r+1-s]):
                            freq[s+j] += count
                            opt[s+j] = min(opt[s+j], best[s]+c)
                ways, best = freq, opt
            expected = sum((-1)**h*comb(k, h)*comb(k-1+r-h*(q+1), k-1)
                           for h in range(1+r//(q+1)))
            check(ways[r] == expected and best[r] == q*(k-r))
            total += ways[r]
            runs += 1
    check(runs == 1100 and total == 1814047)
    return runs, total


if __name__ == "__main__":
    print(*check_grid(), "instances and ordered allocations checked with integers")
