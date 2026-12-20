"""Separate rational enclosure of the endpoint of the two-weight region."""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from angle import require
from weights import prod, add, scale, bern, halve


def homogeneous_bound(c, depth=0):
    if max(c) <= 0:
        return 1, depth
    require(depth < 20, "uncertified endpoint")
    (a, i), (b, j) = (homogeneous_bound(v, depth+1) for v in halve(c))
    return a+b, max(i, j)


def main():
    hi = F(209324478695, 10**12)
    lo = F(209324478694, 10**12)
    H = [F(1, 2*j+1) for j in range(49)]
    # 1-(1-hi)(1-v)^2 has nonnegative values on [0,1].
    Q = add([hi, 2-2*hi], scale(-1, prod([hi, 2-2*hi, hi-1], H)))
    intervals, depth = homogeneous_bound(bern(Q))
    require((intervals, depth) == (17, 16), "subdivision count")
    v = F(484541817, 10**9)
    upper = sum(x*v**j for j, x in enumerate(H))+v**49/(99*(1-v))
    require(2*v-lo*(2*v-1)-(1-(1-lo)*(1-v)**2)*upper>0, "lower endpoint")
    print("endpoint", 1-hi, "<= c_* <", 1-lo, "intervals", intervals, "depth", depth)


if __name__ == "__main__":
    main()
