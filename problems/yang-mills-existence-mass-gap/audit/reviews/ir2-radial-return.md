# Radial and covariance review of the infrared density argument

## Decision and boundary

I verified Stack+ packet **1c8bfdbfbdb5dcdc5ea69338f713103c0e4aedf36e68e78dc4ec57b674f3e3e4** before and after this reading. The source SHA-256 is **cb326879cbbc33bcd52fbc6da52d9a2b9d0d4b2e126b75c10626fa4a566322a2**. I reviewed the hypotheses and Sections 2–4, using the charge, absolute-continuity and commutator inputs of the companion trace-threshold source and the stated punctured-cone implication from null-spectrum. I contributed to the underlying radial argument and wrote the separate tensor insert. This is a check of the lead's precise derivation and its domains. The independent full-paper and tensor reviews are separate.

I found no blocking error under the hypotheses. In particular the core excludes the energy origin without excluding null momenta. The argument uses a no-null condition on the stress before deriving the charge algebra. It never needs a no-null condition on the entire Hilbert space. The trace gap and actual Lorentz charge are additional physical inputs. A smooth limiting timelike density alone would not preclude arbitrarily small positive mass.

## Covariance and domains

- **Lines 211–257.** The core consists of whole Schwartz words with compact joint momentum filters. Such a filter can be applied by integration of simultaneous translations in the polynomial reconstruction. The low trace compression is precisely the required condition for two states whose energy supports are strictly below half the trace threshold. The imaginary-time slab, continuation, wedge and Lorentz hypotheses are stated explicitly.
- **Lines 281–332.** The cutoff ratio may be chosen with an added constant in the denominator and equal to one on a uniform open neighborhood of the causal union. Dependence on the word variables is allowed because joint Schwartz tests are part of the hypotheses. A finite normal path has uniformly bounded boost matrices and inverses. Differentiating the profile costs only polynomial factors of the coordinates. The mass-filtered vacuum commutator still vanishes outside the prescribed causal region by the pair of opposing wedges. The spatial cutoff used for changing frequency profiles must be time independent in the normal frame. The common spacetime cutoff applies to the fixed original profile when taking the mass projection limit. This order is justified by the preceding cutoff equivalence. The skew action follows by the product rule and density.
- **Lines 334–390.** Differentiating in the unit normal gives precisely the displayed divergence minus the trace term. The spatial cutoff for the latter term is frame-adapted and time independent. Vacuum trace exclusion applies in that frame by covariance, whereas the compression against the original two vectors is valid for every Schwartz test in the original frame. No energy bound is asserted for those vectors in every frame. Commuting compact multipliers through the linear actions first and the quadratic actions second shows that the compressed output has the input's closed spectral support. Replacing the final compression with a smooth compact multiplier is then legitimate. The infinitesimal geometric action of the Lorentz charge is essential for the tensor calculations. Covariance is established locally where both supports are low. This is enough to test on arbitrarily small overlapping patches.
- **Lines 392–414.** All inverse powers of energy act as compact smooth multipliers on a neighborhood of the given support and all its images. The symmetric ordering in $H^{-1/2}$ makes the skew and symmetric form identities valid on a single invariant domain. In particular $[Z,S]=2HS$ gives $[A,v(S)]=Sv'(S)$, and the factor $1/8$ in $R$ gives exactly $v'A+Sv''/2$. There is no uncontrolled passage from closed operator domains through a sharp spectral projection.

## Density inequalities and alternatives

- **Lines 424–475.** Testing the second commutator against a domain vector with $v=s\chi(s/\epsilon)$ is valid since $R$ can be moved onto the test vector. A uniform bound on $Rv(S)$ is unnecessary. The pointwise limits of $v'$ and $sv''$ isolate the null projection of $A\psi$ exactly. The signed real cross density is $(su)'/2$ by skew symmetry. Cauchy on the positive two-by-two density gives the derivative inequality. The negative derivative of a decreasing cutoff is an approximate delta at strictly positive $s$. Its sign produces $w=\operatorname{Re}\langle A\psi,P_s R\psi\rangle-\operatorname{Re}\langle RA\psi,P_s\psi\rangle$. The indicator never occurs inside a generator. The algebraic relation to the logarithmic second derivative has the displayed factor four.
- **Lines 480–514.** On a rising branch the differential inequality can be multiplied by the nonnegative derivative and integrated. Retaining the factor $e^{-y}$ is necessary to bound the total possible decrease of the squared slope on an arbitrarily long branch. A sufficiently late slope bounded below by a positive number persists, and the negative part of the second derivative is then integrable. Finite total positive-mass measure excludes a limiting logarithmic slope strictly above one. It does not exclude the endpoint one.
- **Lines 516–550.** In the other case each excursion above one has eventual positive slope at most any prescribed small constant. This gives the subpower envelope, including intervals separated by zeros. Testing on the fixed-ratio window with a smooth bump moves both derivatives off the density, with bounded weight $s\partial_s(s\partial_s\phi(s/b))$. The dyadic sum and the absence of null atoms in the two relevant packet laws yield an exponentially decreasing bound for $w(e^{-t})$. In particular the tail integral used to bound positive variation is itself integrable. The truncated logarithm is locally absolutely continuous even across zeros. Its positive variation is finite and it has a lower bound, so the limit exists. Decreasing the truncation then gives a finite limit of the density.
- **Lines 552–596.** The first part applies the preceding theorem to $A\psi$, never directly to a possibly null-bearing $\psi$. The dyadic bound excludes power growth for $g$, so $|(su)'|\le C\sqrt u$. Integrability of $u$ supplies a sequence tending to zero with $su\to0$, and integration gives the claimed square-root bound for the primitive. In the second part the projections in the flux formula can be taken on the open-at-zero interval. The factors involving $R\psi,RA\psi$ then vanish in norm on that interval, yielding little-oh of $\sqrt s$ by Cauchy. The logarithmic-coordinate lower bound on the second derivative extends to zeros by nonnegativity. Two integrations give the one-sided estimate.
- **Lines 598–680.** For a finite list of full tensor multiplets, covariance near the identity leaves the inner region valid even after replacing the input by its transformed cutoff. Each compactly supported test can be multiplied by functions of the mass variable. Thus disintegration against the trace measure gives equality at almost every mass, first for a countable dense collection and then for all small transformations by continuity on compact subpatches. The lift $B^{-1}M_s B^{-*}$ times rotation Haar measure is locally left invariant on a connected open subset of the Lorentz group. Left translations of the section contribute only a rotation depending on momentum. The infinitesimal generators span the tangent space there, so a locally invariant distribution relative to Haar measure is constant. On projecting back, the rest scalar normalization can be absorbed into the mass measure. The proof requires no uniform boost estimate near the null boundary.

## Endpoint test and potential extension

The endpoint $\alpha=1$ in the radial alternative is meaningful even with integrable density. For an algebraic model take the orthogonal sum of measures $s^{-1+1/j}ds$ on $(0,1)$, $j\ge1$, and the profile equal to $2^{-j/2}$ near zero in each summand with a common cutoff near one. On each summand use $A=s\partial_s+1/(2j)$ and $R=s\partial_s^2/2+\partial_s/(2j)$. The smooth profiles extending to zero with uniformly bounded derivatives times the indicated amplitudes, vanishing near one, give the required boundary cancellations in the integration-by-parts identities. The mass measure is finite because $\sum j2^{-j}<\infty$. Its density near zero is $\sum 2^{-j}s^{-1+1/j}$, with logarithmic slope tending to minus one by dominance over each fixed finite initial segment. This tests the radial hypotheses in isolation.

A possible extension of the packet alternative uses $J=su$ and $I=sJ'$. Since $I'=4(g-w)$ is integrable at zero, $I$ has a limit there. A nonzero limit contradicts nonnegative integrability of $u$ by logarithmic growth of $J$. Also $J(0)=0$ by $|J'|\le2\sqrt{ug}$. Apply the proven alternative to $A\psi$. If $g$ tends to a finite limit then $w$ has a finite limit by the flux formula, and integrating twice gives $u(0+)=4(g(0+)-w(0+))$. If $g$ grows at least as a positive power, two integrations transfer such a lower bound to $u$. This gives the alternative even if $\psi$ has a null component. The narrower assertions in the packet suffice for the tensor estimate.

## Exact arithmetic controls

The following calculation passed 1,152 power-law tests and 12 strict mixed-density tests. Deleting the second derivative correction fails for every tested $n>1$.

~~~python
from fractions import Fraction as F
from itertools import product
c = 0
for j,k,n in product(range(-3,9),range(12),range(1,9)):
    # L²((0,1),s^beta ds). On s^k the coefficient of A is ak,
    # and that of R is rk with exponent k-1.
    beta=F(j,4)
    ak=k+(1+beta)/2
    rk=lambda z: z*(z+beta)/2
    lhs=rk(k+n)-rk(k)
    assert lhs==n*ak+F(n*(n-1),2)
    if n>1:
        assert lhs!=n*ak
    # Positive density u=s^(beta+2k) of the monomial.
    assert ak**2==(beta+2*k+1)**2/4
    c+=1
print(c, "radial monomial and flux identities")
c = 0
for t in range(1,13):
    # Mixture u(s)=sum_{j=1}^7 2^-j s^(-1+1/j), s=t^(-420).
    terms=[F(t**(420-420//j),2**j) for j in range(1,8)]
    u=sum(terms)
    du=sum(z*F(1,j) for j,z in enumerate(terms,1))
    g=sum(z*F(1,4*j*j) for j,z in enumerate(terms,1))
    assert du*du < 4*u*g
    c+=1
print(c,"strictly mixed Cauchy controls")
~~~
