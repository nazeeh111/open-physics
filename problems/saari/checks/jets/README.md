# A dominant-mass result and a warning about finite derivatives

These are two separate results about Saari's constant-inertia problem
for spatial Newtonian point masses with positive mass and $G>0$.

## When one body is much heavier

**Restricted four-body theorem.** Fix finite bounds on the ratio of
the largest to smallest of the three lighter masses and on the ratio
of the longest to shortest of the six distances at **one instant**.
If the heaviest mass is sufficiently large compared with the second
heaviest, constant scalar inertia on a collision-free interval containing
that instant implies uniform rigid rotation in the barycentric frame.

The threshold depends on the two bounds. The proof gives no numerical
threshold. It assumes neither coplanarity nor full spatial rank. For the argument without these ratio bounds see the
separate [spatial four-body proposal](../../notes/geometry/README.md).

The proof proceeds in four steps.

1. [Common limiting circle](dominant-primary.md). As the three lighter
   masses shrink, the independent limiting Kepler motions must be circular.
   The first contribution of their mutual attraction forces those circles
   to coincide, with all bodies traveling the same way.
2. [Exact planarity](planarity.md). An expansion along analytic curves
   of initial data rules out vertical motion for the original solutions
   sufficiently far along such a sequence. Steps 1 and 2 work for any
   fixed number of comparable light bodies.
3. [Exact rigidity](limiting-angles.md). With three light bodies, any
   remaining speed in the rotating frame would force the relative angles
   to leave an isolated limiting configuration. The limiting equations
   prevent that exit, including when the angular Hessian is singular.
4. [Uniform statement and rates](uniform.md). Compactness gives the
   theorem above. In any putative counterexample with a dominant mass,
   at least one of the two ratios must grow at least as a positive power
   of the dominant mass ratio.

These are mathematical arguments for review. They have not been
formalized in a proof assistant. No priority claim is made.

## What a finite derivative test can miss

Two certified full-rank initial configurations have a changing edge
and inertia derivatives **one through nineteen exactly zero**. Their
degree-20 coefficients have opposite signs. A separate integration
of the first solution bounds the inertia increase at time 2 between
$1.12207\times10^{-9}$ and $1.12211\times10^{-9}$.

There are also families with arbitrarily large mass ratios. One has
seventeen vanishing derivatives. The other has four distinct masses
and fourteen vanishing derivatives over an open set of mass ratios.
Both have two heavy bodies, a different regime from the theorem above.

[Initial data and verification argument](finite-jets.md) gives the exact
scope. None of these examples has constant inertia on an interval.

Run the integer interval certificates in this directory using standard
Python 3. The first two commands verify the isolated roots and the
mass families. The third runs the independent dyadic replay, including
the continuous-time sign tests.

```sh
python3 -B check.py
python3 -B families.py
python3 -B crosscheck.py
```

Run `python3 -B -m unittest discover -v` here for extra checks. They test
outward rounding, rejection of an altered center, and selected identities
in the dominant-mass argument on exact rational examples. Finite checks
of identities do not establish the limiting theorem.
