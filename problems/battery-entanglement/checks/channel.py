"""Check the odd-family embedding and the unrestricted purity formula."""

from math import prod
from random import Random


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def words(generators):
    # Pauli phase drops out in the squared expectation.
    result = [(0, 0)]
    for x, z in generators:
        result.extend([(a ^ x, b ^ z) for a, b in result])
    return result


def square(u, pauli):
    x, z = pauli
    amp = sum(
        u[i ^ x].conjugate() * a * (-1) ** ((i & z).bit_count())
        for i, a in enumerate(u)
    )
    return int(amp.real) ** 2 + int(amp.imag) ** 2


def check(n, rng):
    size = 1 << n
    parity = size - 1
    c = [(1 << (i // 2), (1 << ((i + 1) // 2)) - 1) for i in range(2 * n)]
    g = [(0, parity)] + [(x, z ^ parity) for x, z in c]
    for i, (x, z) in enumerate(g):
        for y, t in g[:i]:
            require(((x & t).bit_count() + (y & z).bit_count()) % 2, "anticommutation")
    original = words(c)
    extension = [p for s, p in enumerate(words(g)) if s.bit_count() % 2 == 0]
    require(original == extension, "word correspondence")
    atten = sorted(rng.sample(range(1, 24), 2 * n), reverse=True)
    denom = 24**2
    weights = [a * a for a in atten]
    q = [
        prod(x if (s >> i) & 1 else denom for i, x in enumerate(weights))
        for s in range(size * size)
    ]
    rhs = (
        denom
        * (denom + weights[0])
        * prod(denom**2 + x * y for x, y in zip(weights[1::2], weights[2::2]))
    )
    for rep in range(3):
        if rep == 0:
            u = [1] * size
        else:
            u = [complex(rng.randint(-5, 5), rng.randint(-5, 5)) for _ in range(size)]
        moments = [square(u, p) for p in original]
        require(sum(moments) == size * moments[0], "orthogonality")
        lhs = sum(a * b for a, b in zip(q, moments))
        require(lhs <= rhs * moments[0], "unrestricted bound")
        if rep == 0:
            require(lhs == rhs * moments[0], "attainment")


if __name__ == "__main__":
    rng = Random(28381)
    for n in range(1, 7):
        check(n, rng)
    print("Unrestricted product-channel tests passed on one through six qubits.")
