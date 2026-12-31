"""Independent rational checks for the symmetric cloner and flag calculations."""
from fractions import Fraction as Q
from math import comb as choose
from math import prod

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def pole(b, ell):
    return [Q(choose(b-i, ell), choose(b+1, ell+1)) for i in range(b+1)]


def falling(a, count):
    return prod(range(a-count+1, a+1))


def choi(n, b, ell):
    return [Q((ell+1)*(n-b+2*h+1)*falling(b-h, ell)*falling(n+1+h, ell),
              (n+1)*(b+1)*falling(b, ell)*falling(n, ell))
            for h in range(b+1)]


def extreme(n, b, h):
    """Pole vector of the extremal channel from the Clebsch-Gordan isometry."""
    raw = [Q(choose(h, i)**2, choose(b, i)*choose(n-b+2*h, h-i)) for i in range(h+1)]
    return [p/sum(raw) for p in raw] + [Q(0)]*(b-h)


def trace_step(m, ell):
    drop = Q(ell*(ell+1), m*(m+1))
    law = pole(m, ell)
    down = pole(m-1, ell-1) if ell else [0]*m
    stay = pole(m-1, ell) if ell < m else [0]*m
    for i in range(m):
        assert ((m-i)*law[i]+(i+1)*law[i+1])/m == drop*down[i]+(1-drop)*stay[i]


def sectors(n, b):
    columns = [extreme(n, b, h) for h in range(b+1)]
    for ell in range(b+1):
        masses = choi(n, b, ell)
        assert min(masses) >= 0 and sum(masses) == 1
        law = pole(b, ell)
        for i in range(b+1):
            assert sum(c*vec[i] for c, vec in zip(masses, columns)) == law[i]
        if ell < b:
            ratio = Q(ell+2, ell+1)*Q(n-ell+1, n-ell)
            nxt = choi(n, b, ell+1)
            assert all(x <= ratio*y for x, y in zip(nxt, masses))
            assert nxt[0] == ratio*masses[0]


def virtual(m, b, order):
    """Check Taylor coefficients after removing the common normalizer."""
    beta_moment = Q(1)
    for j in range(order+1):
        if j:
            beta_moment *= Q(b+1+j, m+1+j)
        weights = [beta_moment*choose(m+1, ell+1)*choose(j, ell)/(m+1)
                   for ell in range(m+1)]
        for s in range(m, b, -1):
            next_weights = [Q(0)]*s
            for ell, w in enumerate(weights):
                p = Q(ell*(ell+1), s*(s+1))
                if ell:
                    next_weights[ell-1] += p*w
                if ell < s:
                    next_weights[ell] += (1-p)*w
            weights = next_weights
        for i in range(b+1):
            p = sum(w*pole(b, ell)[i] for ell, w in enumerate(weights))
            assert p == Q(choose(j+b-i, j), b+1)


def main():
    for m in range(1, 24):
        for ell in range(m+1):
            trace_step(m, ell)
    print("Verified all one-site decrements through m = 23", flush=True)
    for n in range(1, 13):
        for b in range(n+1):
            sectors(n, b)
    print("Verified sector weights and channel order for 0 <= b <= n <= 12", flush=True)
    for k in (2, 3, 5, 8):
        for b in (1, 3, 6):
            virtual(k*b, b, 32)
    print("Verified 33 coefficients at 12 choices of output size and receiver count")


if __name__ == "__main__":
    main()
