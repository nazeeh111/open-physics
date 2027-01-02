"""A second assignment for two labels with reflected regular singletons.

The input uses the endpoint solver's squared-height format. The function
does not read the probe coordinates, a reference split or an optimal cost.
"""
from fractions import Fraction as Q
from packet_io import problem


def reassign(data, rows):
    """Leave all nonregular columns fixed, and split each regular pair.

    Require one occurrence at each regular site, exact reflection about
    zero and equal residual capacities. The original layout must already
    have the balanced sizes. Raise ValueError outside this narrow domain.
    """
    k, n, sites = problem(data)
    if k != 2 or n % 2 or len(rows) != 2 or any(
            len(row) != len(sites) or sum(row) != n//2 or
            any(type(v) is not int or v < 0 for v in row) for row in rows):
        raise ValueError("expected two equal loads")
    reg = {}
    for i, (a, h, count) in enumerate(sites):
        if rows[0][i] + rows[1][i] != count:
            raise ValueError("different multiplicity")
        ratio = ((1-abs(a))**2 + h) / ((1+abs(a))**2 + h)
        if 4*ratio >= 1:
            if count != 1 or not a or (a, h) in reg:
                raise ValueError("expected distinct noncentral regular singletons")
            reg[a, h] = (ratio, i)
    pairs = []
    for (a, h), (ratio, i) in reg.items():
        if (-a, h) not in reg:
            raise ValueError("unmatched regular site")
        if a < 0:
            pairs.append((ratio, a, h, i, reg[-a, h][1]))
    if sum(rows[0][i] for _, i in reg.values()) != len(pairs):
        raise ValueError("unequal regular capacities")
    answer = [list(row) for row in rows]
    ratio_so_far = Q(1)
    for ratio, _, _, i, j in sorted(pairs):
        # The negative-real-part member loses at -1. Reduce the heavier
        # endpoint's advantage in the first packet. Reverse in packet two.
        take = int(ratio_so_far >= 1)
        answer[0][i], answer[0][j] = take, 1-take
        answer[1][i], answer[1][j] = 1-take, take
        ratio_so_far *= ratio if take else 1/ratio
    if not Q(1, 4) <= ratio_so_far <= 4:
        raise ArithmeticError("regular endpoint span exceeds log 2")
    return answer
