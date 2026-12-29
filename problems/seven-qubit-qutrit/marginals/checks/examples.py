"""Small exact controls. No example here is a rank-three code."""
from itertools import product, combinations
from collections import Counter


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def logical():
    # On three qutrit copies, transposing the shared slot turns each transposition
    # into an unnormalized maximally entangled projector times an identity.
    states = list(product(range(3), repeat=3))
    for i, j, k in states:
        def B(x, y, z):
            return [int(x == y and a == b and z == c) for a, b, c in states]

        def D(x, y, z):
            return [int(x == z and a == c and y == b) for a, b, c in states]

        def Q(x, y, z):
            u = B(x, y, z)
            v = D(x, y, z)
            return [8*int((x, y, z) == s) - 3*u[t] - 3*v[t]
                    + int(x == y and s[0] == s[2] and s[1] == z)
                    + int(x == z and s[0] == s[1] and s[2] == y)
                    for t, s in enumerate(states)]
        for op, scale in ((B, 3), (Q, 8)):
            row = op(i, j, k)
            twice = [0]*27
            for h, n in enumerate(row):
                if n:
                    dest = op(*states[h])
                    require(n == dest[states.index((i, j, k))], "logical symmetry")
                    twice = [a + n*b for a, b in zip(twice, dest)]
            require(twice == [scale*b for b in row], "logical positivity")
    print("Two three-copy logical tests passed on 27 basis vectors.")


def pauli(word):
    flip = sum(1 << i for i, t in enumerate(word) if t in "XY")
    phase = sum(1 << i for i, t in enumerate(word) if t in "ZY")
    # The omitted overall power of i never affects whether a compression is scalar.
    def apply(v):
        return {x ^ flip: s * (-1)**((phase & x).bit_count()) for x, s in v.items()}
    return apply


def five_plus_two():
    """The five-qubit perfect code with the last two bits fixed to zero."""
    v = {0: 1}
    for word in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"):
        u = pauli(word)(v)
        require(not (v.keys() & u.keys()), "cosets")
        v.update(u)
    code = [v, pauli("XXXXX")(v)]
    require(all(sum(a*a for a in w.values()) == 16 for w in code), "norm")
    require(not code[0].keys() & code[1].keys(), "orthogonality")
    num = Counter()
    for k in (1, 2):
        for pos in combinations(range(7), k):
            for letters in product("XYZ", repeat=k):
                E = ["I"]*7
                for i, t in zip(pos, letters):
                    E[i] = t
                y = [pauli(E)(w) for w in code]
                a, b, c, d = (sum(n*w.get(i, 0) for i, n in x.items())
                              for x, w in product(code, y))
                require(b == c == 0 and a == d, "Pauli compression")
                num[k, bool(a)] += 1
    require(num == {(1, False): 19, (1, True): 2, (2, False): 188, (2, True): 1},
            "210 checks")
    require(all(not (r & 96) for x in code for r in x), "fixed last pair")
    print("Dimension two passed all 210 Paulis with three nonzero means and two fixed bits.")


def triangle():
    allowed = [x for x in range(128) if x % 8 not in (0, 7)]
    require(len(allowed) == 96, "triangle support")
    for i, j in combinations(range(7), 2):
        hist = Counter((x >> i & 1, x >> j & 1) for x in allowed)
        require(len(hist) == 4 and min(hist.values()) >= 16, "pair rank")
    require(all(abs(3-2*(x % 8).bit_count()) == 1 for x in allowed), "saturation")
    print("All 21 pairs have full support in the 96-string boundary example.")


def run():
    logical()
    five_plus_two()
    triangle()


if __name__ == "__main__":
    run()
