"""Exact comparison example with k=2, q=2^d and hidden algebraic sites.

The public counts are (q,q-1,1). There can be at most one copy of the
third site in a row. Let j=floor(q/7), a=(q-1-j,-1-j,j*(j+1)-(q-1-j)^2),
B=(q/64)^(1/abs(a[2])) and z_i=(1-B^a_i)/(1+B^a_i). For d>=20 the
ordinary roots satisfy |z_i|<=1/8 and the special root has distance
at least 64/q from both endpoints. On either half at distance w from
the outer endpoint, each ordinary distance ratio is <= 1-w/2. A
special ratio is <= 1+qw/64. Thus the maximum is at an endpoint.

The signed difference of the two endpoint logs at row u is
dot(a,u)*log(B). The negative endpoint contribution cancels in each
exchange. The callback therefore needs integer arithmetic only.
The two-row log regret is q*abs(y-j)*log(B), where the row without a
special copy starts with y+1. At y=j all endpoint logs balance.
The exact optimum has K=1 and is unique up to row order.
"""

from fractions import Fraction as F

from hidden import allocate


def need(test, msg):
    if not test:
        raise ArithmeticError(msg)


def demo(d, beta):
    need(type(d) is int and d >= 20, "need d>=20")
    q = 2**d
    j = q // 7
    a = (q - 1 - j, -j - 1, j * (j + 1) - (q - 1 - j) ** 2)
    t = abs(a[2])
    # |a[i]| log(q/64)/t < 1/4 for i=0,1; tanh(v) <= v on v>=0.
    need(4 * max(abs(a[0]), abs(a[1])) * d < t, "ordinary root bound")

    def score(u):
        return max(0, sum(p * r for p, r in zip(a, u, strict=True)))

    def compare(u, v, w, x):
        z = score(u) + score(v) - score(w) - score(x)
        return (z > 0) - (z < 0)

    run = allocate(2, q, (q, q - 1, 1), compare, beta, ((0, q), (0, q - 1), (0, 1)))
    ordinary, special = sorted(run.table, key=lambda entry: entry[0][2])
    y = ordinary[0][0] - 1
    need(ordinary == ((y + 1, q - 1 - y, 0), 1), "ordinary row")
    need(special == ((q - 1 - y, y, 1), 1), "special row")
    need(score(ordinary[0]) + score(special[0]) == q * abs(y - j), "endpoint gain")
    # D=(d+1)*log(2) + 1 + t_* with t_*>0, h=1/2. This upper bound on
    # regret/(hD) needs no logs or floating-point calls.
    bound = F(2 * q * abs(y - j) * (d - 6), t * (d + 1))
    need(bound <= beta, "tolerance missed")
    return run, bound


if __name__ == "__main__":
    print("d beta signs stop upper(regret/(hD))")
    for d in (96, 512, 4096):
        for beta in (0, F(1, 32), F(1, 2), F(99, 100), 1):
            trial, upper = demo(d, beta)
            # Upward rounding to six decimal places by exact division.
            units = -((-upper * 10**6) // 1)
            print(d, beta, trial.calls, trial.stop, f"{units // 10**6}.{units % 10**6:06d}")
