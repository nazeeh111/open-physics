"""Rational checks for the plane and coherent examples."""
from fractions import Fraction as F


def check(h, name):
    if not h:
        raise ValueError(name)


def proof():
    p = F(2,5)
    q = 1-p
    # |zeta|=1 and {b,f} orthonormal in the last two coordinates.
    c,s = F(4,5),F(3,5)
    check(c*c+s*s == 1 and c*s == s*c, "frame")
    # Real parts of zeta times the nontrivial cube roots are at most
    # -c/2+s*sqrt(3)/2, strictly smaller than c.
    check(3*s*s < 9*c*c, "largest real part")
    # 1/sqrt(5) < 9/20 and sqrt(2/5) < 2/3.
    check(F(1,5) < F(9,20)**2 and F(2,5) < F(2,3)**2, "Bloch radii")
    floor = p*((1-F(9,20))/6-F(1,25))
    check(floor > F(1,50) and q*(1-F(2,3))/2 > F(1,50), "block floor")
    check(F(1,5)**2+F(3,5)+F(3,5)**2 == 1, "pure line")
    check([p/3,2*p/3,q] == [F(2,15),F(4,15),F(3,5)], "marginal")
    x,z = p*F(2,5)+q*F(1,5), p*F(1,5)+q*F(3,5)
    old = p*F(2,25)+q*F(3,25)
    check((x,z,old)==(F(7,25),F(11,25),F(13,125)) and 0<old<x*z, "means")
    t = (1-F(24,25)*c)/3
    r = F(1,9)+F(2,3)*(F(2,3)-t)
    big = p+q*t/r
    check((t,r,big)==(F(29,375),F(189,375),F(31,63)), "domination")
    check(big**50>p**39 and 1-t/r>F(21,25), "logarithmic weight")
    slack = F(1,100)*p*q*F(1,5)**2/2
    check(slack==F(3,62500), "block gap")
    check(F(1,2**21)<floor and slack-2*F(22,2**20)>F(1,200000), "coherence")
    print("Example checks passed. Block gap at least",slack,"nat.")
    print("Coherent gap at least",slack-2*F(22,2**20),"nat.")


if __name__ == "__main__":
    proof()
