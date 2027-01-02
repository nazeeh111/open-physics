"""Replay all bundled bounds and independent arithmetic controls."""
import argparse
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

from check import BASE, GRID, UNIT, power, read, require, two_site, verify, winner


HERE = Path(__file__).resolve().parent
CASES = ((9, 1024), (20, 910), (20, 911), (20, 2335), (20, 2336),
         (24, 512), (32, 2**35), (64, 512))


def direct():
    count = 0
    for n in range(3, 19):
        for j in (1, 3, 9):
            a = Q(16+j, 16)
            lo, hi = power(16+j, 16, n, False), power(16+j, 16, n, True)
            require(lo <= UNIT*a**n <= hi, "power arithmetic")
            z, Z = 1/a, int(a*BASE)
            for r in range(1, n//2+1):
                s = n-r
                exact = ((Q(r, n)**r*Q(s, n)**s*(1-z**n)**n) /
                         ((1+z**r)**r*(1+z**s)**s*z**(r*s)))
                require(two_site(n, r, Z, False) <= UNIT**2*exact <= two_site(n, r, Z, True),
                        "two-site arithmetic")
                count += 1
    print("Direct rational residual tests", count)


def one_root():
    # Check the one-marker equations with exact integer powers, no interval library.
    from find import generate
    N = 1023
    data = generate(2, 512)
    row = data["rows"][0]
    end = GRID*N
    a, B = row["roots"][0], row["B"]
    for sign in (-1, 1):
        v = a+sign*4
        h = v*(N+1)**(N+1)*end**N-(end-v)**(N+1)*N**N
        require(sign*h > 0, "one-root equation")
        beta = B+sign
        g = beta*(BASE**N+beta**N)*(a-sign*4)-(BASE+beta)*BASE**N*end
        require(sign*g > 0, "one-root threshold")
    print("One-root equations checked with unrounded powers")


def negatives():
    initial = read(HERE/"records"/"d9q1024.json")
    tests = 0
    for i in range(15):
        data = deepcopy(initial)
        row = data["rows"][1]
        if i == 0:
            data["d"] = 10
        elif i == 1:
            data["q"] += 1
        elif i == 2:
            data["version"] = "other"
        elif i == 3:
            data["rows"].pop()
        elif i == 4:
            row["roots"].reverse()
        elif i == 5:
            row["roots"][0] += GRID//1000
        elif i == 6:
            row["peaks"][1] += 20
        elif i == 7:
            row["peaks"][0] = row["roots"][0]
        elif i == 8:
            row["roots"][0] = True
        elif i == 9:
            row["B"] -= 3
        elif i == 10:
            row["B"] += 3
        elif i == 11:
            row["Z"] += 3
        elif i == 12:
            row["Z"] -= 3
        elif i == 13:
            row["Z"] = BASE
        else:
            row["unverified"] = 1
        try:
            verify(data)
        except ValueError:
            tests += 1
    require(tests == 15, "bad mutation accepted")
    print("Rejected alterations", tests)


def fmt(a, upper, digits=8):
    """Strict outward decimal formatting, common scientific exponent."""
    k = len(str(a//UNIT))-1
    scale = 10**(digits-1)
    num, den = a*scale, UNIT*10**k
    return f"[{num//den},{(upper*scale+den-1)//den}]e{k-digits+1}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--match", action="store_true", help="also regenerate search rows")
    args = parser.parse_args()
    count = markers = 0
    print("d q r r_two weighted_interval two_site_interval ratio_floor_ppm margin_ppb other_margin_ppb")
    for d, q in CASES:
        data = read(HERE/"records"/f"d{d}q{q}.json")
        require((data["d"], data["q"]) == (d, q), "wrong parameters")
        values = verify(data)
        if args.match:
            from find import generate
            require(generate(d, q) == data, "search drift")
        require(abs(data["rows"][0]["Z"]-data["rows"][0]["B"]) <= 1, "one-marker coincidence")
        weighted, two = zip(*values)
        i, (lo, hi) = winner(weighted)
        j, (old, high) = winner(two)
        require(lo > high, "gap not certified")
        count += len(values)
        markers += len(values)*(len(values)+1)//2

        def margin(costs, r, lower):
            rival = max(h for k, (_, h) in enumerate(costs, 1) if k != r)
            return 10**9*(lower-rival)//rival

        print(d, q, i, j, fmt(lo, hi), fmt(old, high), lo*10**6//high,
              margin(weighted, i, lo), margin(two, j, old))
    print("Certified count rows", count, "exceptional roots", markers)
    direct()
    one_root()
    negatives()


if __name__ == "__main__":
    main()
