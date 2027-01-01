"""Eliminate the other parity sectors for all positive paired distributions."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as Q

support = run_path(str(Path(__file__).with_name("transition.py")))
convert, verify, unbound = (support[k] for k in ("convert", "verify", "unbound"))
tests = list(support["tests"]())


def check(ok, stage):
    if not ok:
        raise ArithmeticError(stage)


def fixed(z, cap):
    # Evaluate P_2,...,P_5 substituting S/T = cap, s = 2+z, h=1+v, R=1+u.
    P = support["P"]
    r, h = 1+P({(1, 0, 0): 1}), 1+P({(0, 1, 0): 1})
    D = 2+r*r
    N = D+h*h
    K, G, E = D-h*h, 2+r+h, 1+r
    C = D+h*(2-r)
    Q0, J2, J3 = z*N+4*h*h, z*N*N+4*K*K, (z+4)*N*N
    S, T = cap.numerator, cap.denominator
    p = 4*Q0*S-z*T*G*G
    u = 4*J2*S-z*T*(C+h*G)**2
    v = 4*J3*S-z*T*(C-h*G)**2
    yield p
    yield p*u-8*E*E*z*T*S*J2
    yield p*v-8*E*E*z*T*S*J3
    yield (u*Q0-2*E*E*z*T*J2)*J3-z*T*(C-h*G)**2*J2*Q0


def run():
    from math import lcm
    for i in range(6):
        left, right = Q(i, 2), Q(i+1, 2)
        cap = max(2*(left+2)/(left+3), (7*left+24)/(4*(left+4))) - Q(1, 10000)
        leaves = []
        for j, p in enumerate(fixed(right, cap)):
            d = lcm(*(Q(x).denominator for x in p.v.values()))
            q = {(k, l): int(x*d) for (k, l, _), x in p.v.items()}
            check(all(k == 0 for _, _, k in p.v), "coefficient specialization")
            total = 0
            for a in [1, -1]:
                for b in [1, -1]:
                    u = unbound(q, a, b)
                    for order in (0, 1):
                        count, _ = verify(convert(u, 1, 1, order),
                                          path=(j+2, 0, a, b, order))
                        total += count
            leaves.append(total)
        print("y", left, right, "cap", cap, "cells", leaves, flush=True)
    print("All four extra comparisons passed.")


if __name__ == "__main__":
    run()
