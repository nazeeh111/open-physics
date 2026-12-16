"""Rational crossing and density controls for local-preparations."""
from fractions import Fraction as Q
from itertools import product

density = bad = 0
# Continuous piecewise-affine B with slopes -3 or -13, integer breakpoints.
for order in (7, 8, 9, 10, 11, 12):
    for slopes in product((3,13),repeat=7):
        b=a=irregular=Q(0)
        for step in slopes:
            delta = a-b
            length = Q(1) if step>order else min(Q(1),delta/(order-step))
            irregular += length
            b -= step
            a = max(a-order,b)
        assert -a==3*len(slopes)+(order-3)*irregular
        assert (order-3)*irregular <= -b - 3*len(slopes)
        bad += order*irregular > -b - 3*len(slopes)
        density += 1

# Two-level symmetric blocks Y on a third, uncontrolled energy level.
# Y = [[0,1,0],[1,0,c],[0,c,0]], P_s spans e0,e1. Its nonzero singular values
# are sqrt(1+c²). Insert the large coefficient one step farther to see that
# Y^2 e0 is governed precisely by the size of the *second* low-band column.
inputs = dropped = 0
for c in range(1,65):
    K2 = 1 + c*c
    R = 8*K2
    assert R*R >= K2
    # If only the vacuum norm is known one might take R=8.
    dropped += 8*8 < K2
    inputs += 1
# For a much stronger separation choose Y e0=e1 and Y e1=e0
# orthogonal to remote high columns: arbitrary remote norms do not matter.
geometric = 0
for N in range(6,16):
    n = N+2
    for j in range(2,64):
        assert Q((j+1)**N,(j-1)**n) <= Q(3**N,(j-1)**2)
        geometric += 1

assert (Q(7,8)*Q(3,16))**2>=Q(1,8)**2
assert (1-Q(1,8))**2*(1-Q(1,64))>Q(1,2)**2
print("affine length checks and lost-slope failures",density,bad)
print("cutoff controls and vacuum-only failures",inputs,dropped)
print("band summation controls",geometric)
