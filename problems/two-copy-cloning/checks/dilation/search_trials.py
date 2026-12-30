"""Optional search regression on 28 local problems. Only this suite needs NumPy."""

import random
import warnings
from fractions import Fraction as Q

from interior import search
from model import Model, tables
from proof import verify
from sharp import direct


def main():
    from test_strategy import random_game

    warnings.simplefilter("error")
    rng = random.Random(948734)
    count = 0
    gap = Q(0)
    trials = [
        ("bob", (Q(1, 8), 1)),
        ("alice", (-1, -1)),
        ("alice", (Q(-1, 3), Q(1, 8))),
        ("bob", (1, 1)),
    ]
    for a, b in [(1, 1), (1, 2), (2, 1), (2, 2), (2, 2), (2, 2), (2, 2)]:
        game = random_game(rng, a, b)
        for player, cuts in trials:
            data = tables(game, player)
            model = Model(data, cuts)
            code, reason = direct(data, cuts)
            lo, hi = verify(model, search(model))
            if (code == "yes" and hi < 1) or (code == "no" and lo == 1):
                raise ValueError(
                    f"search conflicts with direct test at trial {count + 1}: {reason}"
                )
            if not (0 <= lo <= hi <= 1 and hi - lo < Q(1, 1000)):
                raise ValueError(f"inconclusive search at trial {count + 1}")
            gap = max(gap, hi - lo)
            count += 1
    print(f"Verified {count} visibility intervals. Largest width approximately {float(gap):.3g}.")


if __name__ == "__main__":
    main()
