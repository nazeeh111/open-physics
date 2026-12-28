"""Rational checks for the one-sided estimate and its attaining strategy.

Run this file with the standard library from the repository. The adjacent
readouts_game.py provides the eight-dimensional local strategy and exact
arithmetic in its cubic field.
"""

from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
GAME = run_path(str(HERE / "readouts_game.py"))
require = GAME["require"]


def constants():
    def cubic(s):
        return s**3 - 2*s**2 - 17*s + 2

    low, high = F("5.197"), F("5.198")
    require(cubic(low) < 0 < cubic(high), "cubic root")
    # The derivative is increasing and positive from five onward.
    require(3*5**2 - 4*5 - 17 > 0, "monotonicity")
    d, k, g, upper_g = map(F, ("1.299", "0.385", "0.952", "0.954"))
    require(low/4 > d and 2/low < k, "d and k")
    require(g < 4/(high-1) < 4/(low-1) < upper_g < 1, "g")
    theta, r, lam = F(1, 5), F(4, 5), F(3, 4)
    require(theta+r == 1 and 1/(1-lam) == 4, "two projections")
    require(4*d*d*lam*theta > 1, "cross term")
    a, b = F("1.779"), F("0.1678")
    require(a == 2*g-F(1, 8) and 24*a/25-4*k > b > 0, "angle terms")
    cap = k*k/4 * (1/g+6/a+2/(25*b))
    require(cap < F("0.182"), "three squares")
    margin = F(1, 512)
    loss = d*r-margin
    require(loss > upper_g and 1+g-F("0.182")-(2*upper_g+r)**2/(4*loss) > F("0.002"),
            "last square")
    require(F(1, 8)-F(8, 4096) > F(3, 25), "opposite error")
    require(2+k+theta < F(13, 5), "mean error")
    require(F(13, 5)**2*F(16, 3)/(4*F(3, 25)) < 76, "variation cost")
    require(F(13, 5)+19+34+F(100, 1024) < 56, "cube root")
    require(56 == 4*14 and 4096*4 == 16384, "game normalization")
    # Using 1/4 in place of 1/5 for the angle would invalidate this check.
    wrong = 15*a/16-4*k
    bad = k*k/4 * (1/g+6/a+2/(16*wrong))
    require(1+g-bad-(2*upper_g+r)**2/(4*loss) < 0, "negative control")
    print("All rational margins passed. The angle negative control failed as expected.")


def standard(vector, wire, alice):
    """Project on one Bell state by averaging pairs of amplitudes."""
    result = dict.fromkeys(GAME["ROWS"], GAME["ZERO"])
    for ref, a, b in GAME["ROWS"]:
        x, label = a if alice else b
        if (ref ^ x) & wire:
            continue
        alt = (x ^ wire, label)
        y = (ref ^ wire, alt, b) if alice else (ref ^ wire, a, alt)
        result[ref, a, b] = (vector[ref, a, b]+vector[y])/2
    return result


def check_strategy():
    GAME["game"]()
    S = GAME["S"]
    require(S*(S-1)*(S-1) == 2*(S-1)+16*S, "parameter identity")
    for question, vector in enumerate(GAME["vectors"]()):
        if question in (1, 2):
            a = standard(vector, 3 ^ question, True)
            b = standard(vector, question, False)
            require(a == b == standard(a, question, False), "single pass")
            norm = GAME["squared"]
            require(norm(a).sign() > 0 and (norm(vector)-norm(a)).sign() > 0,
                    "both common outcomes occur")
    print("Both orientations vanish on both successful mixed answers.")


def asymmetric():
    """At question 01 the Pauli flip by one player changes only that test."""
    basis = GAME["BASIS"]
    zero = dict.fromkeys(GAME["ROWS"], GAME["ZERO"])
    for wire in (1, 2):
        state = zero.copy()
        for r in range(4):
            a = ((r & 2) ^ (wire & 2), 0)
            b = ((r & 1) ^ (wire & 1), 0)
            require(a in basis and b in basis, "local basis")
            state[r, a, b] = GAME["ONE"]
        h = standard(state, 2, True)
        c = standard(state, 1, False)
        require((h, c) == ((state, zero) if wire == 1 else (zero, state)), "recheck")
        restored = {(r, (a ^ (wire & 2), i), (b ^ (wire & 1), j)): x
                    for (r, (a, i), (b, j)), x in state.items()}
        require(standard(restored, 2, True) == standard(restored, 1, False) == restored,
                "both game tests pass after the response")
    print("One-pass and reflected examples verified.")


if __name__ == "__main__":
    require(__debug__, "run with assertions enabled")
    constants()
    check_strategy()
    asymmetric()
