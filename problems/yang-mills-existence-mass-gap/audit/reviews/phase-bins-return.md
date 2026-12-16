# Mixed words and spectral bins

Verified Stack+ packet 7e6f654a43805b425a5f6a71fc4ea373ad31a50161f46da6ce4bdf2facee4f81, phase-words.md SHA 862b42b7a128468d811dc329ba24af0ae68baedc4ae64f820601cbb572f85be3. Parts B–C pass using the mixed boundary convergence in A and the stated phasewise locality, common domains and heat bounds. In C the parameter $t$ is the inverse temperature in fixed length units. The operator comparison at vacuum-controlled polynomial order is used in exactly the strengthened form of §4 of the revised sector-cap manuscript.

For a nonzero forward-cone four-vector, its first momentum component under a boost in the same coordinate is strictly monotone in the rapidity. In the conventions with positive boost parameter $q=e^v$, it equals $((E+p_1)q-(E-p_1)/q)/2$. This includes the two null endpoints. Its preimage of each discrete alias has zero Lebesgue measure. Boost covariance, averaging over any interval and strong continuity on the Hilbert space rule out a spectral projection on the alias hyperplanes away from the vacuum. This argument acts inside each fiber, then on the direct integral, so the space of invariant sections need not be one-dimensional. The mean ergodic theorem yields exactly the conditional scalar $a(\chi)$.

For a fixed finite word $D$, put $X=D^*D$ on the common invariant domain. Spacelike commutation gives $\|X\alpha_x(W)\Omega\|^2=\langle X^2\Omega,\alpha_x(W^*W)\Omega\rangle$ at all sufficiently large displacements. The required threshold in the displacement is uniform over each compact family of time translations of $D$. The two norms on the right are finite by all-order mixed convergence for each fixed list, uniformly for the bounded translation parameters. The finitely many remaining translations are covered directly. The weighted graph comparison follows from $\|Dv\|^2\le\|Xv\|\|v\|$. The scalar term uses the fourth moments as stated. Multiplication by an already accessible bounded $h$ and approximation of each finite sum uses only finitely many additional graph seminorms. Ordinary Hilbert convergence of the means without this graph estimate would not suffice.

For a compact energy support the uniform positive-gap heat bound on each label gives boundedness of the scalar spectral test, since the heat may be inverted on that support at fixed cost. Fourier inversion in $L^4(\pi)$ follows by the common dominating fourth moment of $\|Y\Omega_\chi\|^2$, and the transfer to graph seminorms uses the uniform fourth moment of the translated word. Approximate bounded functions of finitely many bounded tests on their common compact range, then pass to the generated sigma field by finite families. Only bounded scalar multipliers must be iterated. On each energy interval use a time test whose Fourier transform has no zero there, dividing by its squared modulus. Central spatial differences converge on bounded energies by the cone. The gapless label set agrees almost everywhere with positivity of all rational curl responses under the angular and unique-vacuum assumptions. A common measurable subset with rational vacuum growth bounds suffices because the weighted comparison controls the operator envelopes from those bounds.

For each fixed scale, the number of amplitude bins and the chosen graph approximants are finite. Graph control of the two displayed lists in C yields the same second and sixth moment budget and the same single insertion estimates as the earlier clipping proof. The unweighted Gibbs vector remains common throughout the bins. No convergence at a number of insertions growing with the period is needed. A positive measure of gapless phases gives the pressure conclusion under the remaining local packing hypotheses. The all-character equal-side application also needs the distinguishability and selected preparation comparison of Local comparison of Wilson tori and exchangeability on thin surfaces. If the liminf of the scaled equal-side discrepancy is finite, these hypotheses force finite support and hence positive atom weight at every supported point. If that liminf is infinite, the respective lower bounds on the equal-side discrepancy already hold. This does not independently imply the corresponding all-character conclusion on the rectangular thermal pressure when there is no finite-support information.

The exact controls cover 99 monotone boosted orbits, 200 commuting graph tests, 192 failures when commutation is deleted, and 34 cases of Hilbert convergence without convergence under an unbounded multiplier.

```python
"""Spectral alias and graph-norm tests for mixed phase words."""
from fractions import Fraction as Q
from itertools import product
from random import Random

boosts=0
for e in range(1,10):
    for p in range(-e,e+1):
        orbit=[]
        for j in range(1,13):
            q=Q(j,4)
            orbit.append(((e+p)*q-(e-p)/q)/2)
        assert all(a<b for a,b in zip(orbit,orbit[1:]))
        boosts+=1
assert len({Q() for _ in range(12)})==1 # the zero four-vector

# Local commuting operators D on the left and W on the right of
# a tensor product. The vacuum may be entangled.
def vec(mat,x):
    return [sum(a*b for a,b in zip(row,x)) for row in mat]
def sq(x): return sum(a*a for a in x)
def inner(x,y): return sum(a*b for a,b in zip(x,y))
def adj(a): return list(zip(*a))
def squared(D,x): return vec(adj(D),vec(D,x))
rng=Random(1283)
tested=bad=0
for _ in range(200):
    mat=lambda n:[[rng.randint(-3,3) for _ in range(n)] for _ in range(n)]
    idx=list(product(range(2),repeat=2))
    d,w=mat(2),mat(2)
    D=[[d[i][k]*(j==l) for k,l in idx] for i,j in idx]
    W=[[w[j][l]*(i==k) for k,l in idx] for i,j in idx]
    x=[rng.randint(-3,3) for _ in range(4)]
    y=squared(D,squared(D,x))
    v=squared(W,x)
    lhs=sq(squared(D,vec(W,x)))
    assert lhs==inner(y,v)
    assert lhs**2<=sq(y)*sq(v)
    wrong=mat(4)
    bad+=sq(squared(D,vec(wrong,x)))!=inner(y,squared(wrong,x))
    tested+=1
assert bad>100
# Graph convergence does not follow from Hilbert norm convergence.
# pi_n=2^-n, D_n=n, v_m(2m)=2^m/(2m).
for m in range(1,35):
    n=2*m
    norm2=Q(1,2**n)*Q(2**m,n)**2
    assert norm2==Q(1,n*n) and norm2*n*n==1
print("strict boost orbits",boosts)
print("commuting graph checks, noncommuting failures",tested,bad)
print("unbounded graph countercontrols",34)

```

## Full article

Verified linked Stack+ packet b1551903296a12b668a971289496a84942422a0dcf6b438a676e428cef086111 and the source phase-words.tex at SHA ea3a221637fed01cdf64c3f3ab79e65c159d0d49b6bb1ef4e1d597e02b105699. Sections 4–5 pass with the hypotheses of Sections 2–3. The bin approximants act only on the first thermal vector in the mixed signal, while the second vector remains the Gibbs vector. The finite and real-time lists are fixed before the period limit and are not translated over the growing grid as phase weights. The real-order sector-cap comparison permits choosing the bounded-growth set by vacuum quantities alone. With $H_n=\exp(Cn^{3/2})$ and $n=\lceil U^{2/5}\rceil$, the two costs $\log H_n$ and $U/n$ are both $O(U^{3/5})$. For the equal-side assertion the listed assumptions of Local comparison of Wilson tori and exchangeability on thin surfaces, Corollary 1.4, are indeed the distinguishability of all finite lists and a common observation reference on the same extraction. Infinite support forces infinite lower scaled pressure discrepancy. In the finite case full support makes each relevant character an atom, so the positive-measure implication applies. The transfer normalization and conversion of the continuous density to multiples of four both check.
