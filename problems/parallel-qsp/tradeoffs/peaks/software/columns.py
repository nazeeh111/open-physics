"""Check two families having seven equal maxima and the secants in Section 7."""

from itertools import permutations, product

from certify import Box, F, bracket, check, log, records


def cheb(x):
    y = x * x
    return ((32 * y - 48) * y + 18) * y - 1


def determinant(matrix):
    total = Box(0)
    for p in permutations(range(len(matrix))):
        term = Box(1)
        for i, j in enumerate(p):
            term *= matrix[i][j]
            if sum(x > j for x in p[:i]) % 2:
                term = -term
        total += term
    return total


def locations():
    r = bracket(lambda x: 4 * x * x - 3, F(4, 5), F(9, 10), 105)
    tests = [Box(-1), -r, Box("-0.5"), Box(0), Box("0.5"), r, Box(1)]
    simple, multiple = [], []
    for a, b in zip(tests, tests[1:]):
        zero = bracket(cheb, a.hi, b.lo, 100)
        simple.append([zero])
        levels = []
        for y in [F(19, 20), F(1, 4)]:
            func = lambda x: cheb(x) ** 2 - y
            levels.append(bracket(func, a.hi, zero.lo, 100))
            levels.append(bracket(func, zero.hi, b.lo, 100))
        levels.sort(key=lambda t: t.lo)
        ordered = [a, *levels, b]
        check(all(u.hi < v.lo for u, v in zip(ordered, ordered[1:])), "pole order")
        multiple.append(levels)
    return tests, simple, multiple


def columns(tests, cells):
    # Items indexed by row, column and leftmost or rightmost pole.
    logs = []
    for a, b in zip(tests, tests[1:]):
        def delta(t):
            return log(abs(b - t)) - log(abs(a - t))
        logs.append([[delta(u[h]) - delta(v[h]) for h in (0, -1)]
                     for u, v in zip(cells, cells[1:])])
    return logs


def average(entries, p):
    return [[pair[0] * w + pair[1] * (1 - w)
             for pair, w in zip(row, p)] for row in entries]


def normal(matrix):
    totals = [sum(col) for col in zip(*matrix)]
    check(all(v.lo > 0 for v in totals), "nonpositive column total")
    return [[v / total for v, total in zip(row, totals)] for row in matrix]


def failures(c):
    return [[i + 1, j + 1] for i, row in enumerate(c) for j, x in enumerate(row)
            if x.sign() != (1 if j in (i - 1, i) else -1)]


def orientation(a):
    return determinant([[Box(1), -a[-1][j], -a[0][j]] for j in (1, 2, 3)])


def side_checks(a):
    for i, row in enumerate(a):
        for tail in (row[:max(0, i - 1)], row[i + 1:][::-1]):
            check(all(x.hi < 0 for x in tail), "tail sign")
            check(all(x.lo > y.hi for x, y in zip(tail, tail[1:])), "tail order")
    check(orientation(a).lo > 0, "outer determinant")


def tests_for_family(points, cells, multiple):
    entries = columns(points, cells)
    left = failures(average(entries, [F(1)] * 5))
    right = failures(average(entries, [F(0)] * 5))
    check(left == ([[j + 1, j] for j in range(1, 6)] if multiple else []),
          "left choices")
    check(right == ([[j, j] for j in range(1, 6)] if multiple else []),
          "right choices")
    # Independent choices, including an overlap of consecutive secants.
    for p in product((F(0), F(1)), repeat=5):
        side_checks(normal(average(entries, p)))
    grid = [F(9, 20), F(1, 2), F(11, 20)]
    for j in range(5):
        for w in grid:
            c = average(entries, [w] * 5)
            check(c[j][j].lo > 0 and c[j + 1][j].lo > 0, "incident signs")
    p = ([grid[2], grid[0], grid[2], grid[0], grid[2]] if multiple
         else [F(1, 2)] * 5)
    c = average(entries, p)
    check(not failures(c), "wrong incident or tail signs")
    a = normal(c)
    side_checks(a)
    minor = determinant(a[:5])
    check(minor.lo > 0, "minor using the first five rows")
    return {
        "poles": [[z.rounded(12) for z in cell] for cell in cells],
        "left_failures": left,
        "right_failures": right,
        "probability_left": [str(w) for w in p],
        "normalized_matrix": [[v.rounded(4) for v in row] for row in a],
        "outer_determinant": orientation(a).rounded(9),
        "minor": minor.rounded(9),
    }


def table(data):
    lines = [r"\begin{tabular}{c rrrrr}", r"\toprule",
             r"Cell & $1$ & $2$ & $3$ & $4$ & $5$ \\", r"\midrule"]
    for i, row in enumerate(data["normalized_matrix"], 1):
        def number(x):
            return ("$" + x + "$" if x.startswith("-") else
                    r"$\color{sea}+" + x + "$")
        lines.append(" & ".join([str(i), *map(number, row)]) + r" \\")
    return "\n".join(lines + [r"\bottomrule", r"\end{tabular}"])


def main():
    check((4 * F(81, 100) - 1) ** 4 * (19 - 20 * F(81, 100)) < 81,
          "internal critical value")
    points, simple, multiple = locations()
    data = {"positions": [x.rounded(12) for x in points]}
    for key, cells in (("simple", simple), ("multiple", multiple)):
        result = tests_for_family(points, cells, key == "multiple")
        data[key] = result
        print(key, "pole count", sum(map(len, cells)),
              "outer determinant", result["outer_determinant"],
              "five-row minor", result["minor"])
    print("tail and orientation checks on 64 endpoint patterns")
    print("incident checks cover 243 mixture choices per family")
    records(__doc__, "columns.json", data,
            {"cells-table.tex": table(data["multiple"])})


if __name__ == "__main__":
    main()
