"""Exact cochain identities and word-sorting controls. Python 3.10+."""
from itertools import product
from random import Random


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def neg(x):
    return tuple(-v for v in x)


def norm2(x):
    return sum(t*t for t in x)


def act(p, x):
    return tuple(x[abs(i)-1]*(1 if i > 0 else -1) for i in p)


def inv(p):
    return tuple(p.index(i)+1 if i in p else -p.index(-i)-1 for i in range(1, 4))


def cochains(R, rng):
    dims = (4, 4, R)
    basis = tuple(tuple(1 if i == j else 0 for j in range(3)) for i in range(3))
    dirs = range(3)
    sites = tuple(product(*(range(m) for m in dims)))
    rotations = [(1, 2, 3), (1, 3, -2), (2, 3, 1), (-2, 1, 3), (3, -2, 1)]
    g = {(x, i): rng.choice(rotations) for x in sites for i in dirs}

    def move(x, i, r):
        z = list(x)
        z[i] = (x[i]+r) % dims[i]
        return tuple(z)

    def shift(i, A, adj=False):
        if adj:
            def at(x):
                y = move(x, i, -1)
                return act(inv(g[y, i]), A[y])
        else:
            def at(x):
                return act(g[x, i], A[move(x, i, 1)])
        return {x: at(x) for x in sites}

    def minus(A, B):
        return {x: add(A[x], neg(B[x])) for x in sites}

    def plus(*args):
        return {x: add(*(a[x] for a in args)) for x in sites}

    def deriv(i, A, adj=False):
        return minus(shift(i, A, adj), A)

    def lap(A):
        return plus(*(deriv(i, deriv(i, A), True) for i in dirs))

    nonzero = 0
    for _ in range(6):
        X = [{x: tuple(rng.randrange(-4, 5) for _ in dirs) for x in sites}
             for i in dirs]
        div = plus(*(deriv(i, X[i], True) for i in dirs))
        for i in dirs:
            def curl(j):
                return minus(deriv(j, X[i]), deriv(i, X[j]))
            total = plus(deriv(i, div), *(deriv(j, curl(j), True) for j in dirs))
            comm = plus(*(minus(shift(i, shift(j, X[j], True)),
                                 shift(j, shift(i, X[j]), True)) for j in dirs if j != i))
            assert total == plus(lap(X[i]), comm)
            if total != lap(X[i]):
                nonzero += 1
                assert total != minus(lap(X[i]), comm)
    assert nonzero == 18
    # Each mixed block is one translated multiplication.  Compare its
    # Hilbert--Schmidt norm against the direct forward commutator instead.
    totals = [0, 0]
    for e in basis:
        A = {x: e for x in sites}
        for i, j in product(dirs, repeat=2):
            if i == j:
                continue
            for adj in (False, True):
                C = minus(shift(i, shift(j, A, adj)), shift(j, shift(i, A), adj))
                totals[adj] += sum(norm2(v) for v in C.values())
    assert totals[0] == totals[1] > 0
    return nonzero


def sort(letters):
    if len(letters) <= 1:
        return tuple(letters), 0
    mid = len(letters)//2
    l, c = sort(letters[:mid])
    r, d = sort(letters[mid:])
    values = list(l+r)
    swaps = c+d
    for i in range(len(values)):
        while i and abs(values[i]) < abs(values[i-1]):
            values[i], values[i-1] = values[i-1], values[i]
            swaps += 1
            i -= 1
    assert swaps-c-d <= len(l)*len(r)
    stack = []
    for value in values:
        if stack and value == -stack[-1]:
            stack.pop()
        else:
            stack.append(value)
    return tuple(stack), swaps


def main():
    rng = Random(302441)
    n = sum(cochains(r, rng) for r in range(1, 7))
    m = 0
    for r in range(1, 21):
        for _ in range(8):
            steps = [3]*r
            for _ in range(r*r):
                j = rng.randrange(1, 4)
                steps.extend([j, -j])
            rng.shuffle(steps)
            word, swaps = sort(steps)
            assert word == (3,)*r
            assert 0 <= swaps <= len(steps)*(len(steps)-1)//2
            m += 1
    print(f"{n} mixed cochain checks reject the wrong sign, {m} winding reductions")


if __name__ == "__main__":
    main()
