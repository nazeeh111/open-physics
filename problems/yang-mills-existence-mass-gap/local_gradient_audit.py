"""Fourier signs, overlap weights, and optional diamond-averaging constant."""
from cmath import exp
from math import pi, sqrt
from itertools import product


def modes():
    # Exact transform convention on an odd torus, with arbitrary complex f.
    n = 5
    points = list(product(range(-2, 3), repeat=3))
    dot = lambda a, b: sum(v*w for v, w in zip(a, b))
    freq = [k for k in points if dot(k, k) != 0]
    coeff = {k: complex(k[0]+k[2]**2, k[1]-k[0]**2) for k in freq}
    phase = lambda k, y: exp(2j*pi*dot(k, y)/n)
    df = {y: [sum(1j*k[i]*coeff[k]*phase(k, y) for k in freq)
              for i in range(3)] for y in points}
    g = {y: [sum(1j*k[i]*phase(k, y)/dot(k, k) for k in freq)/n**3
             for i in range(3)] for y in points}
    for x in points:
        shift = lambda y: tuple((a-b+2)%n-2 for a, b in zip(y, x))
        pred = sum(dot(g[shift(y)], df[y]) for y in points)
        true = sum(coeff[k]*phase(k, x) for k in freq)
        assert abs(pred-true) < 1e-10
    print("Complex Newton evaluations checked", len(points))


def overlap():
    # In d=3 use the exact integrated homogeneous potential.
    c = 0
    for R, D, E in product([2.**i for i in range(-10, 11)], repeat=3):
        b = 4*R
        volume = 4*pi*b**3/3
        exact = volume/D if D >= b else 2*pi*(b*b-D*D/3)
        estimate = min(volume*E, exact)
        assert estimate <= 2.001*volume/(1/E+D)
        c += 1
    print("Integrated d=3 Newton bounds checked", c)


def constants():
    assert sqrt(7680/pi)+2 < 52
    assert sqrt(1728/pi)/(1-.086**2/4) < 23.5
    assert 2/23.5 < .086
    assert sqrt(1728/pi)/(1-(1/12)**2/4) < 24
    assert 2/24 == 1/12
    print("Constants checked")


if __name__ == "__main__":
    modes()
    overlap()
    constants()
