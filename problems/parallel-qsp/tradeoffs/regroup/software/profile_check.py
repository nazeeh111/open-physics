"""Finite checks of the two-site formula for arbitrary regrouping shapes."""
from itertools import combinations_with_replacement, product

from packet_io import require


def partitions(n, bound):
    """All descending integer partitions of n."""
    if n == 0:
        yield ()
    for j in range(min(n, bound), 0, -1):
        for rest in partitions(n-j, j):
            yield (j,)+rest


def main():
    shapes = profiles = choices = 0
    for d in range(2, 11):
        for q in range(1, 6):
            for profile in combinations_with_replacement(range(q+1), d):
                # Majorization at every cut, without using any logarithms.
                a, j = divmod(sum(profile), d)
                total = 0
                for p, count in enumerate(reversed(profile), 1):
                    total += count
                    require(total >= a*p+min(j, p), "prefix comparison")
                profiles += 1
        for groups in partitions(d, d):
            if len(groups) == 1:
                continue
            cuts = {0}
            for width in groups:
                cuts.update([p+width for p in cuts])
            scores = [0]*d
            for placements in product(*(range(w+1) for w in groups)):
                j = sum(placements)
                if j < d:
                    scores[j] = max(scores[j], sum(max(0, d*t-j*w)
                                                    for t, w in zip(placements, groups)))
                    choices += 1
            for j in range(d):
                predicted = max(min(p*(d-j), j*(d-p)) for p in cuts)
                require(scores[j] == predicted, "wrong shape deficit")
                u = min(j, d-j)
                require(scores[j] == max(min(p*(d-u), u*(d-p))
                                         for p in cuts if 2*p <= d), "folding error")
            shapes += 1
    print("Multiplicity profiles", profiles)
    print("Grouping shapes", shapes, "placements", choices)


if __name__ == "__main__":
    main()
