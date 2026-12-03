"""Exact arithmetic checks of cubic-orbit detection and its rest-mode exception."""
from itertools import permutations, product
from math import prod

PERIOD = 127
PRIME = 509                 # PRIME - 1 is divisible by PERIOD
ROOT = pow(2, 4, PRIME)
assert pow(ROOT, PERIOD, PRIME) == 1 and ROOT != 1


def rotations(v):
    for perm in permutations(range(3)):
        parity = (-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
        for signs in product((-1, 1), repeat=3):
            if prod(signs)*parity == 1:
                yield tuple(signs[i]*v[perm[i]] for i in range(3))


def nodes(momentum, orbit):
    return [pow(ROOT, sum(i*j for i,j in zip(v, momentum)) % PERIOD, PRIME) for v in orbit]


def recover(moments, z):
    """Lagrange polynomial coefficients recover each vector coefficient separately."""
    out = []
    for i, zi in enumerate(z):
        polynomial = [1]
        denominator = 1
        for j, zj in enumerate(z):
            if i == j:
                continue
            denominator = denominator*(zi-zj) % PRIME
            updated = [0]*(len(polynomial)+1)
            for k, c in enumerate(polynomial):
                updated[k] -= c*zj
                updated[k+1] += c
            polynomial = [c % PRIME for c in updated]
        out.append(sum(a*b for a,b in zip(polynomial, moments))
                   * pow(denominator,-1,PRIME) % PRIME)
    return out


if __name__ == "__main__":
    orbit = list(rotations((1,2,4)))
    assert len(set(orbit)) == 24
    p = next(p for p in product(range(1,20),repeat=3) if len(set(nodes(p,orbit))) == 24)
    z = nodes(p,orbit)
    coeff = [(i*i+5*i+7) % PRIME for i in range(24)]
    values = [sum(a*pow(b,j,PRIME) for a,b in zip(coeff,z)) % PRIME for j in range(24)]
    assert recover(values,z) == coeff
    # At rest all phases coincide; opposite coefficients are then invisible.
    zero = nodes((0,0,0),orbit)
    assert all(pow(zero[0],j,PRIME) == pow(zero[1],j,PRIME) for j in range(24))
    print(f"Recovered all 24 coefficients modulo {PRIME} at {p}; rest nodes coincide.")
