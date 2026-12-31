#!/usr/bin/env python3
"""Uniform certificates for two mass families, including four distinct masses."""

import json
from pathlib import Path

from check import (Box, Dual, PAIRS, SCALE, bracket, centered_square, diff, dot,
                   expand, isolate, require)


def initial_family(params, delta, ratio, epsilon):
    """The outer derivative tracks epsilon. The inner one tracks the unknowns."""
    zero = params[0] * 0
    one = zero + 1
    if ratio is None:
        a, b, z, c, d, w, ratio, x = params
        h = k = i = j = u = v = y = zero
    else:
        a, b, z, c, d, w, x, h, k, i, j, u, v, y = params
        ratio = zero + ratio

    def fixed(t):
        return Dual(t, [zero])

    small = Dual(zero + epsilon, [one])
    second = one + delta
    mass = [fixed(one), fixed(second), small, small * fixed(ratio)]
    speed = fixed(((one + second) / 8).sqrt()) + small * fixed(x)
    radial = small * fixed(y)
    positions = [(zero, zero, one), (zero, zero, -one), (a, b, h), (c, d, k)]
    pos = [tuple(fixed(t) for t in p) for p in positions]
    vel = [(speed, fixed(zero), radial), (-speed, fixed(zero), -radial),
           (fixed(i), fixed(j), fixed(z)), (fixed(u), fixed(v), fixed(w))]
    return mass, pos, vel


def divided(params, delta, ratio, epsilon, degree):
    """Enclose F/epsilon as the integral of its epsilon derivative on a segment."""
    mass, pos, vel = initial_family(params, delta, ratio, epsilon)
    _, potential = expand(mass, pos, vel, degree)
    virial = centered_square(mass, vel) - potential[0]
    if ratio is None:
        values = [virial, *potential[2::2]]
    else:
        momentum = sum(mass[i] * mass[j] * dot(diff(pos[i], pos[j]), diff(vel[i], vel[j]))
                       for i, j in PAIRS) / sum(mass)
        values = [momentum, virial, *potential[1:]]
    return [v.grad[0] for v in values]


def verify_geometry(params, delta, ratio, epsilon):
    a, b, _, c, d = params[:5]
    require((a*d - b*c).hi < 0, "zero tetrahedral volume possible")
    _, pos, vel = initial_family(params, delta, ratio, epsilon)
    speed = dot(diff(pos[0], pos[2]), diff(vel[0], vel[2]))
    require(speed.value.hi < 0, "pair 13 should be approaching")
    if ratio is None:
        ratio = params[6]
        require(delta.lo == delta.hi == 0, "equal large masses needed")
    else:
        require(delta.hi < 0, "large masses may coincide")
    require(0 < ratio.lo <= ratio.hi < SCALE, "ratio outside (0,1)")
    require(epsilon.hi < SCALE + delta.lo, "small mass may reach the large masses")


def main():
    data = json.loads(Path(__file__).with_name("families.json").read_text())
    print("Two equal heavy masses, 0 < epsilon <= 1e-16", flush=True)
    epsilon = Box(0, SCALE // 10**16)
    zero = Box(0, 0)
    center = [Box.enclose(s) for s in data["symmetric"]]
    params = isolate(center, lambda t: divided(t, zero, None, epsilon, 14),
                     SCALE // 10**9)
    verify_geometry(params, zero, None, epsilon)
    coeff = divided(params, zero, None, epsilon, 16)[-1] / 153
    bracket("[t^18] I / epsilon", coeff, "7.85e-14", "7.89e-14")

    print("Four distinct masses, 0 < epsilon <= 1e-25", flush=True)
    width = SCALE // 10**25
    epsilon = Box(0, width)
    delta = Box.enclose(data["delta"]).widen(width)
    ratio = Box.enclose(data["ratio"]).widen(width)
    center = [Box.enclose(s) for s in data["distinct"]]
    params = isolate(center, lambda t: divided(t, delta, ratio, epsilon, 12),
                     SCALE // 10**13)
    verify_geometry(params, delta, ratio, epsilon)
    coeff = divided(params, delta, ratio, epsilon, 13)[-1] / 105
    bracket("[t^15] I / epsilon", coeff, "1.33738e-12", "1.33739e-12")


if __name__ == "__main__":
    main()
