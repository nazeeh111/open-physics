"""Generate two finite comparison lists using an independent chord formula.

NumPy supplies suggestions. A deterministic path using only integer and
rational arithmetic in kernel_game.py decides whether to accept them.
"""
from argparse import ArgumentParser
import json
from pathlib import Path


def proposal(n=256):
    import numpy as np
    u = np.pi*np.arange(1, n+1)/(6*n)
    c = np.maximum(0, np.cos(np.pi/3+u))
    c[-1] = 0
    b = np.cos(np.pi/3-u)
    a = np.cos(u)
    x = c[None, :]
    y = np.sqrt(3)*x

    def integral(t, v):
        # Primitive of log|t+i v|, including the integrable endpoint.
        t = np.abs(t)
        norm = t**2+v**2
        return v/2*np.log(np.where(norm, norm, 1))-v+t*np.arctan2(v, t)

    def chords(r):
        r = r[:, None]
        h = np.sqrt(np.maximum(0, 1-r*r))
        return sum(integral(x+p*r, h+q*y) for p in (-1,1) for q in (-1,1))/(2*np.pi)

    H = chords(a)+chords(b)-chords(c)
    den = 10**13
    upper = np.linalg.solve(H, np.sin(3*u))
    lower = np.linalg.solve(H.T, np.ones(n))
    return dict(order=n, den=den, upper=[round(float(t)*den) for t in upper],
                lower=[round(float(t)*den) for t in lower])


def main():
    from kernel_game import certify, read
    p = ArgumentParser(description=__doc__)
    p.add_argument("--save", type=Path, help="write a new file after verification")
    args = p.parse_args()
    result = proposal()
    a, b = certify(result)
    if args.save:
        with args.save.open("x", encoding="utf-8") as f:
            f.write(json.dumps(result, indent=2)+"\n")
        if result != read(args.save):
            raise ArithmeticError("readback")
    print("Independent chord design, certified bounds", a, b)


if __name__ == "__main__":
    main()
