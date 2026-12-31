# Collision limits of constant-inertia orbits

[The main proof](compactness.md) concerns the whole family at $G=M=I=1$,
for a compact set of positive four-body mass fractions. It proposes an
orbit-independent lower bound on separation, with no numerical value.
The much simpler bound $m_i m_j/U$ in the Lean library fixes a single
potential level. Here $U$ could initially have tended to infinity.

1. [One isolated binary](single.md) cannot account for that divergence,
   for any fixed number of bodies at least three. A forced rotating-frame
   response at the highest frequency of each order gives a finite moment
   problem. Its only solution puts all other bodies on one fixed line.
2. At four bodies the second shrinking edge leaves two separated sites.
   [Two binaries](double.md) includes the case of equal limiting frequencies
   and the case of different scales. The final moment comparison can be
   truncated at harmonic 96.
3. For three bodies at one site, [a middle scale](hierarchy.md) is
   impossible by exterior virial control and the rapid binary response.
4. For [a comparable triple](triple.md), the limiting motion is a
   three-body relative equilibrium. The proof considers a line, a triangle
   with unequal masses, and the equal-mass degeneracy including inclination.

The real-analytic and asymptotic steps are mathematical arguments.
`python3 -B check_triple.py` checks the second and fourth harmonics by
112 exact rational examples. It checks the formulas used in one part of
the proof. It does not prove the compactness assertion by itself or
give uniformity as any mass tends to zero.
