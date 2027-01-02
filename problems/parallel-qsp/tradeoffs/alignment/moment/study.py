"""Rebuild two compressed demonstrations and check every proof row."""
from fractions import Fraction as F
from pathlib import Path
from copy import deepcopy

from solve import build
from verify import encode, parse, read, require, verify


ROOT = Path(__file__).resolve().parent


def instance(k, q, residue, size):
    n = k*q+residue
    sites = [[0, 0, 1]]
    for i in range(size):
        # Two reciprocal coordinates give exact rational complex roots with
        # mildly different distances to the two ends.
        u = 2-F(i+1, 16*n)
        v = F(i % 5, 16*n)
        norm = u*u+v*v
        sites.append([str(u/norm), str(v/norm), (n-1+i)//size])
    return {"k": k, "B": 1, "sites": sites, "witness": 1}


examples = {"mixed": instance(3, 257, 2, 17), "binary": instance(7, 2**44+3, 0, 12)}


def independent_norm(data, proof):
    """Locate the exact continuous maxima of the supplied special examples."""
    _, _, _, _, sites, _ = parse(data)
    first = proof["rows"][0]
    require(sites[0] == (0, 0, 1) and first[0] == 1, "missing sole marker")
    low = high = total_low = total_high = F(0)
    for i, (a, b, c) in enumerate(sites[1:], 1):
        require(F(1, 2) < a <= F(3, 4), "background position")
        # The squared endpoint ratio is ((1-a)^2+b^2)/(a^2+b^2).
        y = (2*a-1)/(a*a+b*b)
        require(0 < y < 1, "background ratio")
        start = sum(y**j/(2*j) for j in range(1, 7))
        end = start+y**7/(14*(1-y))
        low += (c-first[i])*start
        high += (c-first[i])*end
        total_low += c*start
        total_high += c*end
    # The marker controls the left half. On the right half every modulus
    # is bounded by its value at 1. All packets without the marker peak at 0.
    require(total_high < F(2, 3), "right endpoint insufficient")
    a = verify(data, proof)
    require(high <= (1-F(a["fraction"]))*total_low, "direct upper comparison")
    for name, x, y in [("L", total_low, total_high), ("log K", low, high)]:
        print(name, "in trillionths", (10**12*x)//1, -((-10**12*y)//1))


def controls():
    data = examples["mixed"]
    base = read(ROOT/"mixed.proof.json")
    for i in range(9):
        obj, proof = deepcopy(data), deepcopy(base)
        if i == 0:
            proof["rows"][1][1] += 1
        elif i == 1:
            proof["moves"].pop()
        elif i == 2:
            proof["moves"][0][0] = 20
        elif i == 3:
            proof["G"] = [0]*len(proof["G"])
        elif i == 4:
            proof["A"][0] = 0
        elif i == 5:
            obj["witness"] = 0
        elif i == 6:
            proof["moves"][0][1] = "0x0"
        elif i == 7:
            obj["sites"][5][0] = "1/2"
        else:
            move = proof["moves"][0]
            den = int(move[1], 16)
            a, b = [j for j, x in enumerate(move[2]) if 1 < int(x, 16) < den-1][:2]
            move[2][a] = hex(int(move[2][a], 16)-1)
            move[2][b] = hex(int(move[2][b], 16)+1)
        try:
            verify(obj, proof)
        except ValueError as exc:
            if i == 8:
                require(str(exc) == "moment mismatch", "mass-neutral mutation escaped moments")
        else:
            raise ArithmeticError(f"altered case {i} accepted")
    print("Rejected altered certificates or cases", i+1)
    for q in (176, 177, 2**50+3):
        obj = {"k": 2, "B": 1, "sites": [[0, 0, 2*q]], "witness": 1}
        facts = verify(obj, build(obj))
        require((q == 176) == (facts["fraction"] == "0") and
                facts["log_cost_upper_millionths"] == 0, "cutoff control")
    print("Zero-loss and cutoff controls", 3)


def main():
    for name, data in examples.items():
        require(data == read(ROOT/(name+".json")), "input drift")
        proof = read(ROOT/(name+".proof.json"))
        facts = verify(data, proof)
        require(facts["nonconstant_pivots"] > 0 and facts["first_range_certified"],
                "trivial or unqualified demo")
        require(encode(build(data)) == encode(proof), "solver drift")
        print(name, encode(facts))
        independent_norm(data, proof)
    controls()


if __name__ == "__main__":
    main()
