"""Exact coefficients for piecewise constant endpoint-count data.

Each end is a sequence of pairs (right endpoint of depth interval, count).
The left endpoint starts at 0, the last right endpoint must be 2. Depths
and jump budgets can be integers, Fractions or rational strings. The counts
must be nonnegative integers in nonincreasing order. These routines evaluate
terms in asymptotic estimates, not finite upper bounds for a norm ratio.
"""

from fractions import Fraction as F


def rational(x):
    if not isinstance(x, (int, str, F)):
        raise TypeError("use an exact rational input")
    return F(x)


def histogram(width, intervals):
    """Lengths for each count residue. Check that all depths are covered."""
    if not isinstance(width, int) or width < 2:
        raise ValueError("width must be an integer at least two")
    result = [F(0)] * width
    start = F(0)
    previous = None
    for stop, count in intervals:
        stop = rational(stop)
        if not start < stop <= 2:
            raise ValueError("endpoints must strictly increase in (0,2]")
        if (
            not isinstance(count, int)
            or count < 0
            or (previous is not None and count > previous)
        ):
            raise ValueError("expected nonincreasing integer counts")
        result[count % width] += stop - start
        start = stop
        previous = count
    if start != 2:
        raise ValueError("the last interval must end at depth 2")
    return result


def largest(lengths, values, budget):
    """Integral over the best set of length at most budget for nonnegative values."""
    total = F(0)
    for value, h in sorted(zip(values, lengths, strict=True), reverse=True):
        if budget <= 0 or value <= 0:
            break
        used = min(h, budget)
        total += used * value
        budget -= used
    return total


def coefficients(width, left, right, jumps=(1, 1)):
    """Return A, B, a+min(A,B), and the scalar growing-width expression.

    Use separate jumps for the two ends. No cutoff is applied to the data.
    The scalar growing-width expression uses the count divided by the width.
    The weak-limit estimate requires additional input on a sequence of lists.
    """
    k = width
    ends = [histogram(k, left), histogram(k, right)]
    budgets = [rational(t) for t in jumps]
    if len(budgets) != 2 or any(t < 0 or t > 1 for t in budgets):
        raise ValueError("give a budget in [0,1] for each endpoint")

    def best(values):
        return max(largest(h, values, J) for h, J in zip(ends, budgets, strict=True))

    a = F(k - 1, 4 * k)
    d = F(k * k // 4, k * k) - a
    A = F(0)
    mean = [F(0)] * k
    for j in range(1, k + 1):
        row = [F(max(0, 2 * c - 2 * k * (j <= c) - (j - 1)), 2 * k) for c in range(k)]
        A += best(row) / k
        for c, gain in enumerate(row):
            mean[c] += gain / k
    excess = [max(F(0), g - d) for g in mean]
    B = max(J * d + largest(h, excess, J) for h, J in zip(ends, budgets, strict=True))
    periodic = [
        F(c * c if 2 * c <= k else (k - c) * (3 * c - k), 4 * k * k) for c in range(k)
    ]
    return A, B, a + min(A, B), F(1, 4) + best(periodic)


def checked_examples():
    # The repeated-distance bands have zero residue on the right.
    for k in range(2, 43, 2):
        for h in [F(0), F(1, 4), F(1, 2), F(1)]:
            row = coefficients(
                k, [(1, 8 * k + k // 2), (2, 0)], [(1, 8 * k), (2, 0)], (h, h)
            )
            if row[3] != F(1, 4) + h / 16:
                raise ArithmeticError(row)
    # Odd depths of length 1/4, and a second data set with the same jumps.
    for stop in ["1/4", "1"]:
        row = coefficients(
            2,
            [(stop, 3), (1, 2), (2, 0)] if stop != "1" else [(1, 3), (2, 0)],
            [(1, 2), (2, 0)],
        )
        if 2 * row[2] != F(1, 4) + F(stop) / 4:
            raise ArithmeticError(row)
        print("Odd length", stop, "width-two power", 2 * row[2])
    for k in [2, 3, 4, 8, 24, 48]:
        # One complete period of equally spaced count residues on (0,1).
        steps = [(F(i, k), k + 1 - i) for i in range(1, k + 1)] + [(2, 0)]
        row = coefficients(k, steps, steps)
        print("Complete period", k, *row)


if __name__ == "__main__":
    checked_examples()
