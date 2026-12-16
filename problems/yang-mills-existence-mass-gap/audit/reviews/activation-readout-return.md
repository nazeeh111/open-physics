# Endpoint detector and entropy

I verified Stack+ packet 1bb757d1768d3dc3aa45e247d16924d07f46899d2ccb7b998e1530ef734b2180 at exact-activation.tex SHA 9daf4e3283442ead69f60aa37b621f89ca9150a2345cc002aa28a2bacfae28e5. Sections 5–6 pass using the supplied wave packet and amplitude projection estimates. The positive-mass and phase assumptions remain necessary in this argument. It supplies no independent proof of a positive mass.

For the controlled swap let $VQ$ be the partial isometry on the positive singular range. Then $F_0=VQV^*$ is a projection and the estimates on $QV^*\xi,QV^*\eta$ kill the unwanted outputs. On $\varphi$ the error in replacing it by $VQ\xi$ is of the prescribed order. The identity $[L,D]=i\int k'(u)\alpha_u(A)\,du$ has the correct sign. On the graph domain the commutator term cancels the leading energy in the inverse swap on $\varphi$. Both swapped vectors therefore have graph errors of order $R^{-\gamma/2}$. Evolution in the graph norm is uniformly bounded on the fixed rotation interval. The term involving $U\eta$ in the energy expectation is estimated by moving $L$ to this vector, where its norm is small. The expansion around $i\varphi$ costs $O(R^{-\gamma})$ by the graph estimate times the motion estimate. A mere norm bound on the error of the rotated state would not justify this energy precision.

For the detector the frequency restriction yields the exact detailed-balance factor $e^{-Pm/2}$. The scalar identities $F\le4G$ and $1-F=(1-G)^2(1+G)^{-2}$ give the false-positive and squared missed-event errors. Commutators with remote unitaries of the filtered field and its adjoint are bounded by the Schwartz tails, since the specified spacing ensures $2R+d+a/256<(a-2R)/64$. The support bound also applies to the differentiated integral. The inverse commutator identity uses $\|(1+G)^{-1}\|\le1$. Summation of the resulting tails over a three-dimensional grid is uniform for exponents greater than three.

The entropy proof is valid without a jointly measurable family of detector outcomes. For each fixed finite-rank input, the chain of conditional output entropies telescopes. Each binary ensemble has an accessible information bound using a measurement depending on its prefix, since this application of the Holevo bound is separate from every other prefix. Undoing the prefix leaves only the unknown suffix and the current bit. The suffix perturbation of its success probability is at most $p$ times the commutator row sum by telescoping conjugations. The energy differences add since each remote unitary commutes with the corresponding difference. Removing the energy cutoff at fixed period and site count requires no entropy continuity for the full state. The remaining binary entropies are continuous, and the bounded increments and first energy moment converge. Keeping only the input-one relative entropy gives $p(q\log(1/p)-O(1))$, including the degenerate zero-success case. This retains the exact activation exponent after setting $R=t^{1/\gamma}$ and $p=e^{-mt-A_0}$. Fix the constant $A_0$ before increasing $t$, and each $t$ before increasing the period.

The controls below use noncommuting projectors onto overlapping superpositions of one-excitation states with commuting binary preparations. There are 265 conditional prefix checks, 151 exact rational squared detector defects and 320 exact support inequalities.

```python
"""Prefix tests with overlapping noncommuting one-excitation projectors."""
from fractions import Fraction as Q
from itertools import product
from math import log

def mass(x,p):
    return p**sum(x)*(1-p)**(len(x)-sum(x))

def effect(y,i):
    n=len(y)
    if sum(y)!=1:
        return Q()
    return Q(9,25) if y[i] else (Q(16,25) if y[(i+1)%n] else Q())

def entropy(p):
    return 0 if p in (0,1) else -p*log(p)-(1-p)*log(1-p)

count=0
for n in (3,4,5):
    # The projectors onto (3|i>+4|i+1>)/5 have nonzero commutator.
    # Squared overlap is (12/25)^2, neither zero nor one.
    assert 0<Q(12,25)**2<1
    for pow2 in (3,5,8,14,20):
        p=Q(1,2**pow2)
        total=0
        for i in range(n):
            for z in product((0,1),repeat=i):
                q0,q1=[sum(mass(y,p)*effect((0,)*i+(a,)+y,i)
                         for y in product((0,1),repeat=n-i-1)) for a in (0,1)]
                assert abs(q1-Q(9,25))<=p*(n-i-1)
                assert q0<=p*(n-i-1)
                r=(1-p)*q0+p*q1
                mi=entropy(r)-(1-p)*entropy(q0)-p*entropy(q1)
                floor=p*(Q(9,25)*log(1/p)-log(2+n)-n-log(2))
                assert mi+1e-14>=floor
                total+=mass(z,p)*mi
                count+=1
        # Average output is diagonal Bernoulli product with entropy n H(p).
        assert total<=n*entropy(p)+1e-12

filters=0
for p in range(151):
    x=Q(p,11)
    f=4*x/(1+x)**2
    assert 0<=f<=min(1,4*x) and 1-f==(1-x)**2/(1+x)**2
    filters+=1
for R,d in product(range(1,33),range(10)):
    a=1024*(R+d+1)
    assert 2*R+d+Q(a,256)<Q(a-2*R,64)
print("conditional prefix checks",count)
print("squared detector defects, support margins",filters,320)

```
