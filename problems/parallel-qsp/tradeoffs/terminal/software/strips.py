"""Finite controls for sparse integral chains, aggregates, and the one-donor bill."""

from random import Random


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def net():
    hits = 0
    # Common denominator 3d. The possible breakpoints at zero, a and 1
    # are sufficient for both relevant extrema.
    for d in range(2, 385):
        for n in range(1, d):
            gain = min(d - s + 3 * max(s - n, 0) for s in (0, n, d))
            loss = max(3 * max(s - n, 0) - 2 * s for s in (0, n, d))
            require(gain - loss == min(2 * n, d - n), "one-donor piecewise comparison")
            require(
                12 * (gain - loss) >= 3 * min(n * 2, (d - n) * 4), "closed-band margin"
            )
            hits += 1
    print(f"{hits} exact one-donor margins through denominator 384")


def assignment():
    rng = Random(77882)
    assignments = 0
    targets = 0
    for width in (21, 47, 121, 480, 730, 1139, 2300, 6602):
        for _ in range(90):
            # Start at the vertex v(c), with the right (upper) labels
            # immediately after c. Strips can be larger than one full cycle.
            c = 2 * width // 3 + rng.randrange(-width // 60, width // 60 + 1)
            incoming = rng.randrange(50)
            counts = [incoming + int(j < c) for j in range(width)]
            begin = counts.copy()
            num = rng.randrange(width // 5, 2 * width)
            left = num
            while left:
                length = rng.randrange(1, left + 1)
                complete, residual = divmod(length, width)
                if complete:
                    for j in range(width):
                        counts[j] += complete
                # First-minimum from the actual counts, skipping equal groups.
                # With a vertex state the first entry of minimum is located
                # with binary search.
                for _ in range(residual):
                    lo, hi = 0, width
                    while lo < hi:
                        mid = (lo + hi) // 2
                        if counts[mid] > counts[-1]:
                            lo = mid + 1
                        else:
                            hi = mid
                    counts[lo] += 1
                left -= length
            expected = [
                incoming + (num + c + width - 1 - j) // width for j in range(width)
            ]
            require(counts == expected, "first-minimum order")
            for j in range((7 * width + 9) // 10, 3 * width // 4):
                require(counts[j] > begin[j], "upper-label receipt")
                targets += 1
            assignments += num
    print(f"{assignments} link assignments and {targets} upper-label receipts")


if __name__ == "__main__":
    net()
    assignment()
