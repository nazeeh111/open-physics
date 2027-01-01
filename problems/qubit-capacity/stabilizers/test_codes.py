"""Concrete entropy and code tests for main.tex, using only the standard library.

Run with python3 -I -B test_codes.py. The entropy checks are numerical. The
quotient probabilities for the full codes use exact integer counts.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import log2, sqrt
from random import Random


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def entropy(values):
    return -sum(x*log2(x) for x in values if x)


def basis(rows):
    """Binary row reduction on integers with one bit per column."""
    pivots = {}
    for v in rows:
        while v:
            pivot = v.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = v
                break
            v ^= pivots[pivot]
    return [pivots[j] for j in sorted(pivots, reverse=True)]


def pauli(text):
    """Pack X coordinates first, then Z coordinates."""
    n = len(text)
    check(set(text) <= set("IXYZ"), "Pauli string")
    x = sum(1 << j for j, char in enumerate(text) if char in "XY")
    z = sum(1 << j for j, char in enumerate(text) if char in "ZY")
    return x | (z << n)


def css(n, x_rows, z_rows):
    return n, x_rows + [z << n for z in z_rows]


def coherent_information(n, rows, t):
    """Push the physical error law to both quotient spaces independently."""
    mask = (1 << n) - 1
    B = basis(rows)
    B_dual = [((v & mask) << n) | (v >> n) for v in B]
    k = n-len(B)
    check(all(0 < v < 1 << (2*n) for v in B), "row size")
    check(all((v & w).bit_count() % 2 == 0 for v in B for w in B_dual),
          "checks commute")

    def coset(v):
        for row in B:
            if (v >> (row.bit_length()-1)) & 1:
                v ^= row
        return v

    def syndrome(v):
        return sum(((v & row).bit_count() % 2) << i for i, row in enumerate(B_dual))

    num, den = t.numerator, t.denominator
    weights = (den+3*num, den-num, den-num, den-num)

    def projected_entropy(project):
        dist = {0: 1}
        for i in range(n):
            x, z = 1 << i, 1 << (n+i)
            new = defaultdict(int)
            for error, weight in zip((0, x, z, x ^ z), weights):
                if not weight:
                    continue
                shift = project(error)
                for pos, count in dist.items():
                    new[pos ^ shift] += count*weight
            dist = new
        total = (4*den)**n
        check(sum(dist.values()) == total, "quotient normalization")
        return entropy(v/total for v in dist.values())

    return k, k - projected_entropy(coset) + projected_entropy(syndrome)


def outer_example():
    """Five-qubit outer checks on pairs and triples, plus a rank-one site."""
    sizes = (2, 3, 2, 2, 3)
    n = sum(sizes)+1
    rows = []
    start = 0
    for m in sizes:
        for i in range(start, start+m-1):
            rows.append("I"*i + "ZZ" + "I"*(n-i-2))
        start += m
    for r, word in enumerate(("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ")):
        lifts = []
        for m, letter in zip(sizes, word):
            lifts.append({"I": "I"*m, "Z": "Z"+"I"*(m-1), "X": "X"*m}[letter])
        rows.append("".join(lifts) + ("Z" if r == 0 else "I"))
    return n, list(map(pauli, rows))


def figure_example():
    x_rows = [int(x, 2) for x in ("111000000", "000111000", "000000111")]
    z_rows = [int(x, 2) for x in ("110110000", "011000110", "000011011")]
    check(z_rows[0] | z_rows[1] | z_rows[2] == 511, "figure site coverage")
    for subset in range(1, 8):
        z = 0
        for i, row in enumerate(z_rows):
            if subset >> i & 1:
                z ^= row
        check(z.bit_count() >= 4, "figure Z distance")
    return css(9, x_rows, z_rows)


def test_full_codes():
    # Controls where the channel signs are known exactly.
    single = (1, [])
    for n, rows in (single, figure_example()):
        for t, sign in ((Q(0), -1), (Q(1), 1)):
            k, info = coherent_information(n, rows, t)
            check(abs(info-sign*k) < 1e-10, "channel endpoint")
    print("Noiseless and completely mixed controls passed.")

    mixed = css(10, [0b11, 0b11100, 0b111100000],
                [0b0001101111, 0b0110011000, 0b1010100011, 0b0101001100])
    even = css(9, [0b11, 0b110, 0b111000, 0b111000000],
               [0b000011111, 0b011110000])
    cases = [
        ("Bell factor", (2, [pauli("XX"), pauli("ZZ")]), Q(351, 500)),
        ("One axis", css(6, [], [63, 51, 42]), Q(351, 500)),
        ("Five-qubit outer", outer_example(), Q(351, 500)),
        ("Figure 1", figure_example(), Q(169, 250)),
        ("Mixed block sizes", mixed, Q(169, 250)),
        ("Even and common-flip blocks", even, Q(169, 250)),
        ("Four-site example", css(4, [15], [3, 6]), Q(169, 250)),
    ]
    for label, (n, rows), endpoint in cases:
        for t in (Q(10127, 15000), endpoint):
            k, info = coherent_information(n, rows, t)
            check(info < 1e-10 and (not k or info < 0), label)
            print(f"{label:29} t={str(t):>11}   n={n:2}   k={k}   Ic={info:.9f}")


def test_overlap():
    """Inspect the 192-site matrix directly, without enumerating physical errors."""
    columns = [j for j in range(256) if j & 3]
    n = len(columns)
    words = [sum(((j & v).bit_count() % 2) << i for i, j in enumerate(columns))
             for v in range(256)]
    check(n == len(set(columns)) == 192 and 0 not in columns, "no dual pair")
    check(len(set(words)) == 256, "eight independent rows")
    check({v.bit_count() for v in words[1:4]} == {128}, "A weights")
    check({v.bit_count() for v in words[4:]} == {96}, "B outside A weights")
    check((words[1] | words[2]).bit_count() == n, "X coverage")
    d = min(v.bit_count() for v in words[4:])
    check(2**8 * Q(5, 6)**d <= Q(59, 100*(d+1)), "distance criterion")
    print("Overlapping family of length 192 passed the exact weight criterion.")


def test_block_priors(t):
    """Compare noisy and sampled restrictions for arbitrary nonuniform priors."""
    seed = Random(9301)
    p = (1-t)/2
    u = t/(1-p)
    tests = 0
    for m in range(3, 8):
        n = 1 << m
        half = n >> 1
        mask = n-1
        noise = [0.0]*n
        # A quotient symbol identifies x with its bitwise complement.
        for x in range(n):
            mass = p**x.bit_count() * (1-p)**(m-x.bit_count())
            v = 0 if x else u**m
            j = min(x, mask ^ x)
            noise[2*j] += mass*(1+v)/2
            noise[2*j+1] += mass*(1-v)/2
        check(abs(sum(noise)-1) < 1e-12, "parity channel normalization")
        for j in range(12):
            if j == 0:
                law = [1]*half
            elif j < 4:
                law = [0]*half
                law[0] = 1
                law[seed.randrange(1, half)] = 10**j
            else:
                law = [seed.randrange(100)**(1+j % 5) for _ in range(half)]
            total = sum(law)
            P = [x/total for x in law]
            Y = [sum(a*noise[y ^ (2*x)] for x, a in enumerate(P)) for y in range(n)]
            actual = entropy(Y) - entropy(noise)
            bound = 0.0
            for subset in range(n):
                k = subset.bit_count()
                mass = 0.454**k * 0.546**(m-k)
                out = defaultdict(float)
                for x, a in enumerate(P):
                    out[min(x & subset, (mask ^ x) & subset)] += a
                bound += mass*entropy(out.values())
            check(actual <= bound + 1e-11, "common-flip comparison")
            tests += 1
    print(f"t={t:.9f}   {tests} common-flip block priors passed.")


def test_hybrid():
    """Compute the four-site example without the closed entropy formula.

    Enumerate all flag patterns and classical outputs. For each output the
    quantum part is a mixture of the two states indexed by T. Use their
    2-by-2 Gram matrix to find the two nonzero eigenvalues of each block.
    """
    t = 10127/15000
    r, p = (1+t)/2, (1-t)/2
    u = t/r

    def output_entropy(channels, label):
        words = [(a, a, a, b) for a, b in product(range(2), repeat=2)
                 if label is None or a ^ b == label]
        values = []
        for flags in product(range(2), repeat=4):
            # Flag one means BSC for W and the nonorthogonal pair for D.
            branch = r**sum(flags) * p**(4-sum(flags))
            classical = [i for i, ch in enumerate(channels) if ch == "W" and flags[i]]
            quantum = [i for i, ch in enumerate(channels) if ch == "D"]
            overlap = u**len(quantum) if all(flags[i] for i in quantum) else 0
            for outcomes in product(range(2), repeat=len(classical)):
                weights = [0.0, 0.0]
                for word in words:
                    mass = branch/len(words)
                    for i, y in zip(classical, outcomes):
                        mass *= (1+u if word[i] == y else 1-u)/2
                    weights[word[0]] += mass
                a, b = weights
                gap = sqrt((a-b)**2 + 4*a*b*overlap**2)
                values.extend(((a+b+gap)/2, max(0.0, (a+b-gap)/2)))
        check(abs(sum(values)-1) < 1e-12, "hybrid state trace")
        return entropy(values)

    def information(channels):
        return (output_entropy(channels, None)
                - (output_entropy(channels, 0)+output_entropy(channels, 1))/2)

    difference = information("WDDW")-information("DDDW")
    check(0.000596055397 < difference < 0.000596055399, "hybrid counterexample")
    print(f"Direct four-site information difference = {difference:.12f} bits.")


if __name__ == "__main__":
    test_full_codes()
    test_overlap()
    test_hybrid()
    test_block_priors(10127/15000)
    test_block_priors(169/250)
