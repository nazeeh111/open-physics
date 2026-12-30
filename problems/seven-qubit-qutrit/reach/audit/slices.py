"""Check the four groups of slice equations as bilinear forms, including the nine extra letters."""
from itertools import product, combinations
from math import gcd


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def rank(rows):
    piv = {}
    for v in rows:
        z = dict(v)
        while z:
            k = min(z)
            if k not in piv:
                piv[k] = z
                break
            b = piv[k]
            x, y = z[k], b[k]
            t = {i: y*z.get(i, 0)-x*b.get(i, 0) for i in b.keys() | z.keys()}
            g = gcd(*t.values())
            z = {i: a//g for i, a in t.items() if a}
    return len(piv)


def signed(i):
    return (-1)**i.bit_count()


def local(x):
    # Matrices of epsilon times I, X, Z, XZ, respectively.
    return {"I": ((0, 1), (-1, 0)), "X": ((1, 0), (0, -1)),
            "Z": ((0, -1), (-1, 0)), "Y": ((1, 0), (0, 1))}[x]


def tensor(letters):
    v = {(0, 0): 1}
    for op in letters:
        matrix = local(op)
        v = {(2*a+i, 2*b+j): z*matrix[i][j] for (a, b), z in v.items()
             for i, j in product(range(2), repeat=2) if matrix[i][j]}
    return v


def multiply(pair, triple):
    return {(8*i+a, 8*j+b): s*t for (i, j), s in pair.items()
            for (a, b), t in triple.items()}


def alternating(n):
    for i, j in combinations(range(n), 2):
        yield {(i, j): 1, (j, i): -1}


def slices():
    pair = {(i, 3-i): signed(i) for i in range(4)}
    skew = {(i, 7-i): signed(i) for i in range(8)}
    singles = [tensor(w) for w in product("IXZY", repeat=3) if w.count("I") == 2]
    first = [multiply(pair, s) for s in alternating(8)]
    mixed = [multiply(a, s) for a in alternating(4) for s in singles]
    rows = [multiply({(i, j): 1}, skew) for i, j in product(range(4), repeat=2)]
    on_triple = [multiply(pair, s) for s in singles]
    require(list(map(len, (first, mixed, rows, on_triple))) == [28, 54, 16, 9], "counts")
    return first+mixed+rows, on_triple


def restrict(forms, h):
    out = []
    for form in forms:
        x = {}
        for (i, j), val in form.items():
            x[j] = x.get(j, 0)+val*h.get(i, 0)
        out.append({k: a for k, a in x.items() if a})
    return out


def word(*labels):
    return {int(k, 2): 1 for k in labels}


def check():
    short, extra = slices()
    all_rows = short + extra
    # An independent construction via the flip mask and sign mask for
    # [h, E z]. Row i of h pairs with column 31-i of E z.
    paulis = [{(i, (31-i) ^ a): signed(i)*signed(b & ((31-i) ^ a)) for i in range(32)}
              for a, b in product(range(32), repeat=2) if (a | b).bit_count() <= 2]
    require(len(paulis) == rank(paulis) == rank(all_rows) == rank(all_rows+paulis) == 106,
            "different systems of bilinear forms")
    require(rank(short) == 97, "rank before triple tests")
    print("Bilinear forms on 1024 coordinates. Short rank 97, full and joint ranks 106.")
    bad = word("00000", "11110", "11101")
    left = restrict(short, bad)
    right = restrict(all_rows, bad)
    require((32-rank(left), 32-rank(right)) == (4, 3), "boundary nullity")
    require(all(sum(row.get(i, 0) for i in bad) == 0 for row in left),
            "short test on the counterexample")
    flip = restrict([tensor("IIIIX")], bad)[0]
    require(sum(flip.get(i, 0) for i in bad) == 2, "omitted fifth-site letter")
    print("Boundary example. Omitting the triple singles gives 4 instead of 3. Last X pairs to 2.")
    cases = [
        (6, word("10000", "01000", "00100", "00010", "00001")),
        (5, word("10000", "01000", "00101", "00011")),
        (4, word("11000", "00100", "00010", "00001")),
        (4, word("10000", "01000", "00110", "00101", "00011")),
        (4, word("10000", "01000", "00101", "00010", "00011")),
        (4, {**word("10000", "01001", "00100", "00101", "00010"), 3: 2})]
    count = 0
    for target, h in cases:
        for A in combinations(range(5), 2):
            order = [*A, *(i for i in range(5) if i not in A)]
            permuted = {int("".join(format(i, "05b")[j] for j in order), 2): a for i, a in h.items()}
            M = restrict(all_rows, permuted)
            require(32-rank(M) == target, (target, A))
            require(all(sum(v*row.get(i, 0) for i, v in permuted.items()) == 0 for row in M),
                    ("missing self-pairing", target, A))
            count += 1
    print(count, "distinguished pairs for the six representatives. All full nullities agree.")


if __name__ == "__main__":
    check()
