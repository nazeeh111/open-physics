"""Exact arithmetic checks for adaptive one-node differences and collars."""
from collections import Counter
from itertools import product

# Complex numbers below are Gaussian integers smaller than 2**30.
weights = (37, 37, 1, 1)
chi = 1j


def shift(path, j, s, suffix=False):
    return tuple((x + (s if (i >= j if suffix else i == j) else 0)) % 4
                 for i, x in enumerate(path))


def k(x, y):
    return weights[(y - x) % 4]


def sign(x, y):
    return 1 if k(x, y + 1) >= k(x, y - 1) else -1


def f(j, x, y):
    return chi**x * (1 + (j + 1) * (((y - x) % 4) + 1)**3)


def observed(path):
    return sum(f(j, path[j], path[j + 1]) for j in range(1, len(path) - 2))


def path_weight(path):
    value = 1
    for x, y in zip(path, path[1:]):
        value *= k(x, y)
    return value


def check_signs():
    patterns = Counter()
    wrong = 0
    for n in (1, 2, 3):
        # A left and a right auxiliary collar node are both included.
        for path in product(range(4), repeat=n + 3):
            vals, adjusted = [0], [0]
            for j in range(1, n + 1):
                x, y = path[j:j + 2]
                v = f(j, x, y)
                vals.append(v)
                adjusted.append(f(j, x, (y + 1) % 4) if sign(x, y) == 1
                                else (1 + chi) * v - chi * f(j, x, (y - 1) % 4))
            vals.append(0)
            adjusted.append(0)
            total = 0
            for i in range(1, n + 2):
                x, y, z = path[i - 1:i + 2]
                a, b = sign(x, y), sign(y, z)
                patterns[(a, b, i in (1, n + 1))] += 1
                left = shift(path, i, a, a == b)
                right = shift(path, i + 1, a, True) if a == b else path
                assert left[:i] + left[i + 1:] == right[:i] + right[i + 1:]
                coeff = 1 if a == 1 else -chi
                val = adjusted[i - 1] - vals[i - 1] + chi * vals[i] - adjusted[i]
                assert val == coeff * (observed(left) - observed(right))
                total += val
                assert min(path_weight(left), path_weight(right)) >= path_weight(path)
                wrong += path_weight(shift(path, i, -a, a == b)) < path_weight(path)
            assert total == (chi - 1) * observed(path)
    assert len(patterns) == 8 and wrong > 0
    return sum(patterns.values()), wrong


def check_collars():
    full, extend = 0, 0
    for L in range(2, 10):
        for K, p, q in product(range(1, L), range(1, 4*L), range(1, 4*L)):
            T = 2*K + p + q
            # Pair strip [0,K] with the oppositely oriented [K+p,2K+p].
            old = [(j, 2*K+p-j) for j in range(K + 1)]
            if max(p, q) <= 2*L:
                assert T < 6*L
                full += 1
                continue
            if p > 2*L:
                both = old + [(K+j, K+p-j) for j in range(1, L + 1)]
                left, right = q, p-2*L
            else:
                both = [((-j) % T, 2*K+p+j) for j in range(L, 0, -1)] + old
                left, right = q-2*L, p
            assert len({x for pair in both for x in pair}) == 2*len(both)
            assert min(left, right) >= 1 and 2*(len(both)-1) + left + right == T
            assert all((b-a) % T == (c-d) % T == 1
                       for (a, c), (b, d) in zip(both, both[1:]))
            assert L <= len(both)-1 <= 2*L
            extend += 1
    return full, extend


if __name__ == "__main__":
    print("adaptive differences, sign errors detected:", *check_signs())
    print("short complementary arcs, disjoint extensions:", *check_collars())
