# Independent return on the low-mass band estimate

## Decision

I verified Stack+ packet **e9924b4d6435364502079b78e66cdad454f71831b3c044810ddb7b58c3b10197**. The frozen source has SHA-256 **c1466f8b5d6a0e344d5458265df9321c4a14cc99f230b001bb85686cc398032a**. I checked the new sections from line 714 onward using the pinned wedge and punctured-light-cone results, as well as the hypotheses and prior proof. The first estimate after the commutator identity in the iteration lost a factor depending on the minimum energy. I reported it and checked the repaired live revision **8376e29cf8f2a579cd32936980cc455bcc0ef4d29b5149d9e694c9216f3f9dbc**, including the newly appended examples and scope. The packet retained its integrity and later correctly reported a change of the manuscript. The findings below are specific to these two source digests.

The repair resolves the error. I found no further mathematical blocker under the stated assumptions. The band estimate is a necessary restriction for a theory satisfying the trace exclusion, wedge condition and absence of a null contribution to the stress. It leaves room for an absolutely continuous, gapless spectrum. Application to the designated gauge theory needs the physical trace and null hypotheses in that same phase.

## Identified defect and resolution

In the frozen source, lines 975–985 bound the term with $CZ\eta$ by using the preceding inequality twice. This gives $B e^{-2}\|ZCZ\eta\|\|Z\eta\|$. The other term costs $B e^{-1}\|ZC\eta\|\|Z\eta\|$. The original common factor $B/e$ is insufficient when $e<1$. The live revision uses $B\max(e^{-1},e^{-2})$ and also carries it into the iterated bound. The theorem constant may depend on this fixed lower energy, so neither exponent changes.

A discriminating test uses the reduced $H,S,C,Z$ relations only. In $L^2(1,2)$ with coordinate $h$, take
\[
 \eta(h)=\exp[-1/(h-1)-1/(2-h)],\quad H=\alpha h,\quad S=H^2,\quad
 C=\alpha^{-1}\left(\partial_h h\partial_h-(h\eta')'/\eta\right).
\]
The domain consisting of $\eta$ times smooth functions with all derivatives of at most polynomial endpoint growth is dense, invariant and eliminates boundary terms. Then $Z=[C,S]/4=\alpha(h^2\partial_h+h)$, $C\eta=0$ and $Z\eta\ne0$. At $e=\alpha$, $B=4\alpha^2$, the left side of the original estimate scales as $\alpha^2$ and its right side as $\alpha^3$. This tests the algebraic estimate and carries no claim of a full field-theoretic realization.

## Other proof checks

- **Spin-two density, lines 714–738.** The scalar contribution is absent on the interval in question. The angular annulus used to divide out the $00$ polarization can be chosen with nonzero thickness and sufficiently small outer radius to leave energy clearance for the prescribed $s_0$. The positive weight and its reciprocal have bounded log-coordinate derivatives on the indicated tail. This proves the claimed density regularity with the correct $s^{-2}$ factor.
- **Projected vacuum commutator, lines 740–850.** The invariant-mass projection commutes with both real boosts and the wedge conjugation. The latter follows from antiunitarity and $JU(x)J=U(jx)$, which gives the mass-preserving transformation $-j$ on momentum. A translated wedge with plane normal $\mathbf x/|\mathbf x|$ separates a neighborhood of $x$ from the compact word whenever $|\mathbf x|>|t|+L$. This yields a support bound independent of the projection cutoff. The narrower time profiles can be used at fixed, time-independent spatial cutoff and then with that cutoff removed. The divergence for the quadratic field is $2x_0\Theta$. A coordinate factor differentiates the frequency test and does not enlarge its support. The final limit in the mass cutoff uses the original fixed profile with a smooth common causal cutoff. This ordering is essential. A bounded-energy projection in place of the invariant-mass projection would not preserve the real wedge spaces.
- **Domains and signs, lines 852–936.** Compressing the three currents first gives maps into $P_<\mathcal H$. The translated first moments have only multiplier terms in their commutators with smooth compact functions of the joint generators. This proves support preservation before iteration. The quadratic current has derivative terms involving the already localized lower moments and second derivatives acting on momentum multiples. A smooth compact cutoff at the known support removes the sharp projection in the output, so the common polynomial domain is preserved. The sign of the boost term is determined by $x_i=-x^i$. Expanding $Z=(D_0H+HD_0-\sum_i(L_iP_i+P_iL_i))/2$ gives $[Z,H]=S$, $[Z,P_i]=0$ and $[Z,S]=2HS$. The second-derivative term in $[C,u(S)]$ has positive sign and coefficient $4HS$. Approximation of the first two derivatives suffices because the commutator on a fixed vector follows from the Fourier multiplier identity of order two. This involves no assertion that convergence in Hilbert norm can be passed through an arbitrary unbounded operator.
- **Support, weights and iteration, lines 946–1057.** A gap for the single vector permits a smooth spectral separation, and all products applied to the two pieces still have disjoint joint supports. The estimate for a gap is independent of its width. Writing $bC$ for each second-order term is essential for the uniform derivative costs on $S/b$. When moving a coefficient left across the word, one only commutes the coefficient, leaving the momentum factors in place. Thus no additional unbounded generators are needed. Each derivative replaces one unit of operator weight, and each second derivative replaces two. The sum is at most $3n+1$. In the transfer argument the adjoint identity is a form identity on the common domain. The sharp band projection is used solely in the first entry after all differentiations, never as input to a generator. Squaring doubles the available total weight. Cauchy–Schwarz and taking roots update the small-band norm exponent from $1-2^{-j}$ to $1-2^{-j-1}$. The final squaring converts the norm of the projected vector to a scalar spectral measure with exponent $\theta$.
- **Consequences, lines 1059–1133.** The positive density factor transfers the result to $s^{-2}d\rho_2$. The dyadic model has squared-mass support in intervals from $4^{-j}$ to $\sqrt2\,4^{-j}$ and an actual gap at $2\cdot4^{-j}$. Its lower moment is at least $4^{-j}2^{-\alpha j}$ there. Polynomially small relative widths are harmless for a faster-than-every-power assumption because each iteration order is chosen first. For the last corollary, the lower bound from Theorem 1.2 of the null-spectrum input concerns a nonzero null projection of the full representation. It is compatible with zero null projection of the stress. The divided moment on the left is at least a constant times $b/\log^6(1/b)$. Taking $\theta>1/(1+\tau)$ leaves a strict power margin over $b^{3+\tau}$ after the logarithm, for each fixed ratio. The result is conditional on the trace exclusion as well as both distinct null assumptions and the real wedge property.
- **Live examples and application, lines 1136–1298.** The improved Klein–Gordon trace is $m^2{:}\phi^2{:}$, giving the two-particle threshold and the factor two. In the even massless cyclic sector the two-particle collinear set has zero product shell measure. For fixed other directions and momenta the squared mass increases affinely with the first radius except on a null set, giving absolute continuity. The Wick square creates arbitrarily low timelike weight. The stated heat bounds for finite Wick products hold by moving the uncontracted legs through heat intervals and pairing annihilation kernels against the corresponding individual energies. The distinct-particle products are bounded by the matching power of total energy. Equal-time contact terms are avoided by separation. The full massless linear improvement is the negative test of the no-null step described in the earlier return. The source application keeps the joint Schwartz extensions on one Hilbert space and does not infer the missing infrared hypotheses from the ultraviolet normalization. The locally named companion script was not in the packet. My arithmetic checks below are independent.

## Further estimate available to the author

For $n=1$ the band cost can be reduced from $\delta^{-8}$ to $\delta^{-3}$. Choose $v'$ supported in the middle half of $[1,1+\delta]$, and write $\eta=v(S/b)\psi$. In
\[
  4\|Z\eta\|^2=\langle CZ\eta,S\eta\rangle-\langle Z\eta,S C\eta\rangle
\]
expand $bCZ\eta$ and $bC\eta$ after commuting $v$ to the left. The terms without derivatives cost $O(b\|Z\eta\|)$ by $\|S\eta\|\le(2b/e)\|Z\eta\|$ and the identical support bound for $Z\eta$. The terms with derivatives have total weights at most three and two, respectively. In their other slots insert a smooth band cutoff equal to one on the derivative support. The factor $S\eta/b$ has weight zero and $Z\eta$ weight one after localization. The transfer estimate therefore bounds the error pairings by $C\delta^{-3}\|\Pi\psi\|^{2\theta}$. Absorb the undifferentiated term by Young's inequality. The bound on $\|Z\eta\|^2$ gives the stated improvement for the divided first moment.

In the setting of the punctured-cone corollary this implies that the smooth spin-two density, at every sufficiently small positive mass, can vanish only at isolated zeros of order two. A zero of order at least four would make the adjacent integral $O_b(\delta^5)$, so taking $\theta>3/5$ and letting $\delta$ go to zero would leave only $O(b^2)$, contradicting the lower bound. Accumulation of zeros at a positive interior point would force every derivative to vanish there. For a shrinking ratio $1+b^q$ with fixed $q\ge0$, the same improvement gives a lower bound of order $b^{3+3q+\tau}$ for every $\tau>0$. These strengthenings were sent separately and are outside the two reviewed revisions.

## Independent finite checks

The following exact controls passed with assertions enabled.

~~~python
from fractions import Fraction as F
from itertools import product

# Reduced radial realization on monomials h^m, S=h², Z=h²∂+h,
# H=h, C=∂ h ∂, and u(s)=(s/b)^j.
checks = 0
for m,j,b in product(range(13), range(1,10), (F(1),F(1,2),F(1,17))):
    direct = b*((m+2*j)**2-m*m)/(b**j)
    linear = 4*j*(m+1)/(b**(j-1))
    quad = 4*j*(j-1)/(b**(j-1))
    assert direct == linear + quad
    assert F(m+1+2*j-(m+1),1)/(b**j) == 2*j/(b**j)
    if j > 1:
        assert direct != linear
    checks += 1
print(checks, "radial multiplier cases")

# All branches of leftward derivative commutation. A tuple denotes
# (derivative cost, residual operator weight).
def move(word):
    states = {(0,0)}
    for op in word:
        moves={"C": {(0,2),(1,1),(2,0)}, "Z": {(0,1),(1,0)},
               "H": {(0,0)}}[op]
        states={(a+j,b+k) for a,b in states for j,k in moves}
    return states
count=0
for n in range(1,9):
    for factors in product(("C","CZ"), repeat=n):
        initial=move("Z"+"".join(factors))
        assert max(i+j for i,j in initial) <= 3*n+1
        count += 1
for x,y in (("CZ","H"),("Z","C")):
    assert max(i+j+k+l for i,j in move(x) for k,l in move(y)) == 3
print(count,"word-weight cases plus two bilinear bounds")
for j in range(1,30):
    # Squared masses in [4^(-j), sqrt(2) 4^(-j)].
    left=F(1,4**j)
    edge=2*left
    assert 2*left*left < edge*edge < (4*left)**2
    for q in range(1,10):
        theta=(F(q,q+1)+1)/2
        assert F(2)+1/theta < 3+F(1,q)
print("29 dyadic gap placements and 261 exponent checks")
~~~
