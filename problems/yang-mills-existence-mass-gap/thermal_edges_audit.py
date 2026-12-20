#!/usr/bin/env python3
"""Independent controls for the conditional thermal threshold argument.

The finite traces approach a mixture of phases with continuous excited
spectra. This is an operator model, without a relativistic charge or Wilson
law. Run with Python 3.9+ and its standard library. No input files are used.
"""
from decimal import Decimal as D, localcontext


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def close(actual, target, message):
    check(target > 0 and abs(actual / target - 1) < D("1e-54"), message)


def band(s):
    """Integral of 2**(-s*y) over the unit interval."""
    return (1 - D(2) ** (-s)) / (s * D(2).ln())


def traces(p):
    """Sum normalized heat paths and the growing alternating trace.

    t=2, r=1, w=2, d=1, u=1, L=2. At phase k/p and band coordinate
    j/p, the energies in units of log(2) are 0, M=7+j/p, E=3+(k+j)/p
    and E+1. There is one vacuum per phase. J exchanges the vacuum and
    the uniform M packet, and exchanges the lower and upper bands.
    An auxiliary W sends the vacuum to the uniform upper packet.
    """
    check(p % 4 == 0 and p >= 16, "bad period")
    multiplicity = 2**p
    q = D(2) ** (-D(1) / p)
    grid = [q**j for j in range(1, p + 1)]
    # Count the (k,j) pairs with k+j=n. This sums the full p-by-p array
    # without allocating its entries or raising identical factors repeatedly.
    levels = [(q**n / 8, p - abs(n - p - 1)) for n in range(2, 2*p + 1)]
    check(sum(count for _, count in levels) == p*p, "band multiplicities")
    # Compute the partition function from levels before the energy shift.
    z = p + p * sum((y / 128) ** p for y in grid)
    z += sum(count * (heat**p + (heat/2)**p) for heat, count in levels)
    vacuum = (multiplicity * z) ** (-D(1) / p)
    check(vacuum < D("0.5"), "spectator entropy missing")
    b, wall = 1, p // 2 - 2
    v = p // 2 - 6
    exponent = p // 2
    upward = downward = outside = interior = alternating = D(0)
    norm = p * vacuum**p

    def path(low, high):
        # D has a single step of normalized heat on each side.
        return (low * high)**2 * high**(2*b) * low**(2*(wall - b))

    packet_sq = D(0)
    for y in grid:
        far = vacuum * y / 128
        norm += p * far**p
        # The p identical phases cancel the squared amplitude 1/p.
        outside += path(vacuum, far) + path(far, vacuum)
        packet_sq += (vacuum * far)**2 / p
    alternating += 2 * p * packet_sq**(exponent // 2)
    for heat, count in levels:
        low = vacuum * heat
        high = low / 2
        norm += count * (low**p + high**p)
        upward += count * path(low, high)
        downward += count * path(high, low)
        alternating += 2 * count * (low * high)**exponent
        # S_u D_f^* S_d W S_v, with f(log(2))=1 and W padded.
        amplitude = low * (low * high) * high * (high * vacuum) * vacuum**v
        interior += count * amplitude**2 / p

    close(multiplicity * norm, D(1), "trace at length P")
    s = 1 - D(2)**(-p)
    small = D(2)**(-3*p) * s*s
    close(z, p + p * D(2)**(-7*p) * s + (1 + D(2)**(-p))*small, "partition")
    close(multiplicity * upward, small / (16*z), "input energy or pad")
    close(downward / upward, D(2)**(8-p), "difference sign")
    close(multiplicity * outside, sum((y/128)**4 + (y/128)**(p-4)
                                      for y in grid) / z, "vacuum pairing")
    a2 = sum((y / 128)**2 for y in grid) / p
    alt = 2 * (p * a2**(exponent // 2) + D(2)**(-7*exponent)*s*s) / z
    close(multiplicity * alternating, alt, "growing alternating trace")
    check(alt <= 1, "contraction bound")
    mark = D(2)**(-36) * sum(y**10 for y in grid)**2 / (p*z)
    close(multiplicity * interior, mark, "two interior marks")

    # The bump at the only accepted difference has square exp(-8).
    ratio = D(-8).exp() * upward / (upward + downward + outside)
    return ratio, mark, alt ** (D(1)/exponent)


def controls():
    limit = D(-8).exp() * D(2)**24 / band(4)
    mark_limit = D(2)**(-36) * band(10)**2
    old_err = old_mark_err = D("Infinity")
    old_diag = D("Infinity")
    print("P   rate/log(2)   scaled W/limit   marks/limit   alternating root")
    for p in (16, 32, 64, 128, 256):
        w, mark, root = traces(p)
        rate = -w.ln() / (p * D(2).ln())
        scaled = p * D(2)**(3*p) * w / limit
        rel_mark = mark / mark_limit
        print(f"{p:3} {rate:12.8f} {scaled:16.9f} {rel_mark:13.9f} {root:18.9f}")
        err, mark_err = abs(scaled - 1), abs(rel_mark - 1)
        check(err < old_err and mark_err < old_mark_err, "continuum comparison")
        old_err, old_mark_err = err, mark_err
        # Synthetic scalars B=h^8 and Q=B*W isolate limit order at delta=1.
        # h=3^-N. Doubling N at fixed p enlarges h^-9 Q by 3^N.
        diag = 3**p * w
        check(0 < diag < old_diag and 3**(2*p) * w > diag, "limit order")
        old_diag = diag
    check(abs(rate - 3) < D("0.05") and mark_err < D("0.03"), "edge check")

    # A spurious sector has heat energy P log(2) and letter 2^(3P).
    # Its log2 trace contribution at fixed arity k is -P^2+3Pk.
    # At growing arity P/2 the log2 root is P before trace normalization.
    for p in (64, 128, 256):
        check(all(-p*p + 3*p*k < 0 for k in (1, 2, 4, 8, 16)), "fixed arity")
        check(-p*p + 3*p*(p//2) == p*(p//2), "alternating arity")
    print("Passed sign, entropy, mixed marks, order of limits and replica controls.")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 75
        controls()
