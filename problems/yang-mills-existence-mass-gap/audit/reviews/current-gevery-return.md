# Current moment review, Sections 2–4

**Verdict.** The weighted estimate, energy products and Gevrey iteration pass the mathematical review under the explicitly stated heat, domain, profile and flatness assumptions. Two minor clarifications below require no change to the exponents. The conclusion controls the tail at zero and allows nonempty positive-mass support in every interval above zero.

Checked workspace Stack+ packet `265f975f508203333e3efcb943fce5daeda6f66be2f3313987714c89ffe04b4c`. Its frozen source and directly checked copy both have SHA-256 `4a39cd18962ccd5b20eeaf12d430210b50de692636d80615bf169c07109eec50`. The numbers below refer to that snapshot. This review concerns the conditional analysis. I have not inferred uniform heat bounds for a selected Yang–Mills theory from a numerical finite regulator.

## Findings and exact repairs

1. Minor, lines 302–310. The cutoff version uses `wε=−vε′` and then the second logarithmic derivative of wε. This invokes a third derivative of the smooth cutoff. Take `χ(s/ε)` with one fixed smooth χ zero below one and one above two. The logarithmic derivatives of all fixed orders, in particular one through three, are then uniformly bounded, and the errors are supported where s is small with polynomial costs. The freedom of the proof permits this choice. An arbitrary family having only the first two bounds need not have the third bound.
2. Minor, lines 96–110, 188–198, 420–435 and 586–596. The heat estimate in the proof of the initial block estimate is used for the components of the initial compact word as well as the inserted stresses. The later distinction at lines 745–763 supports this reading. It is helpful to specify this directly in Theorem 1.1. The common exponent p in the growing factorial cost can be restricted to the repeatedly inserted stress components. The initial block exponent is fixed and costs only an exponential factor in n. For the stress claim the required list consists entirely of stress components.

## Reconstruction of the bounds

- The expression for Z in (1.2) matches the half-density normalization. Commuting C₀ through the two momentum factors in S gives the first-order terms `4HD−4∑P_iL_{0i}` and the scalar correction `2H−6H=−4H`. On the filtered domain the fixed energy multipliers are harmless. No spectral support lower bound for S enters.
- In §2, `−[R,v]=w A + dot(w)/2`. Pairing against Aψ gives the term `−∫ddot(w)dν/4` by skew symmetry. Expanding the completed square alone gives `−∫ddot(w)dν/2 + ∫w(dot log w)² dν/4` in addition to the A norm. The difference is therefore `+∫w ddot(log w)dν/4`, with the required positive sign. These are identities on a fixed domain after the cutoff described above. Every vector occurring before the cutoff removal belongs to the domain of all inverse powers by flatness, so the needed domination is only for each fixed j. No estimate uniform in j is borrowed from that limit.
- For `0<γ<1/4` the worst lower bound for `(2−γ)q−1` occurs at j=1 and approaches 17/32 as γ rises to 1/4. Thus the ratio cost is O(1/q). The term with XG uses the factor `s sqrt(w)`, and the FG and FJ terms use `s^(1−γ/2) sqrt(w)`. The extra exponential factor in the latter is bounded by `exp(1/2)`, independently of j. Young's inequality in X and in F yields `F² ≤ Cγ(q^(−3)G² + q^(−2)G² + q^(−4)J²)`. Since q is uniformly bounded away from zero the displayed estimate follows. The extra j denominators for a given ordered word occur at distinct integers and their product is at least the factorial of the number of A occurrences. Reversal of the order in the recursion merely reindexes the binary strings.
- Lines 389–418. On compact energy supports the point forms are meaningful by compact momentum transfer. Undoing each heat factor on a bounded interval costs the exponential at its upper energy. Their product stays bounded by choosing the stated h. Enlarging the intervals for smooth cutoffs and taking a limit removes any need for the sharp projections to preserve the core. The inverse commutator on the i,j block is controlled by a norm-convergent integral with rate at least `(|i−j|−1)/L`. Differentiating the time test and iterating yields the full power bound. The scale L cancels before choosing the derivative order. Translation acts by unitaries preserving the spectral sectors. The constants do not depend on the translation.
- Lines 420–451. Products of a fixed number of smooth compact smearings give arbitrary polynomial summability in each unit-energy jump. The intermediate energies are controlled by the exterior energy and the sum of absolute jumps. Taking high enough fixed derivative orders before summation gives an absolute product sum. Smooth compact energy cutoffs of a joint word are common translation multipliers, converging in the joint Schwartz test space since the frequency is the sum of the slot frequencies. A single smeared field can be applied before taking the limit by joint temperedness. This identifies the absolutely convergent block expansions with the actual word on the domain, without asserting that the sharp energy cutoff lies in the polynomial domain.
- Lines 453–496. Starting at bounded output and vacuum input leaves only one uncontrolled energy jump, through the initial central word. All other signed jumps determine the two chains, and the two ends of the central word are then fixed. There is no extra sum over the jump of that word. The output index count O(n) is absorbed by an exponential. In maximizing `(1+J/n)^B exp(−cJ^(1/σ)/2)` for `B=2np+p₀`, the region `J≥n` may be bounded by `(2/n)^B (2σB/(ce))^(σB)` for positive B. This and the region `J≤n` give the claimed `C^(n+1)n^((σ−1)2np)`; any fixed p₀ leaves only extra polynomial powers in n. The remaining half of the jump exponential is summable independently per stress insertion. The case B=0 costs at most one.
- Lines 501–556. Cauchy's estimate for powers of frequency on a fixed complex neighborhood gives exponential dependence on the order of the physical derivative and a factorial in the integration-by-parts order. Multiplying by the compact Gevrey test absorbs that latter factorial. Real even profiles of integral one follow from an even real cutoff with value one at zero. Rescaling to `f_n` keeps its Fourier support in the allowed window and supplies a factor `n^(−k)` for k time derivatives. Polynomial coordinate derivatives lose no additional n factor since the box size in (4.2) is at least n. Integrating in time cancels the initial normalization. Spatial cutoffs do not affect these time derivatives.
- Lines 558–626. At each fixed commutator order, a cutoff that is one on the causal region and zero outside a larger smooth Euclidean envelope produces a joint Schwartz test. Its omitted part vanishes by locality. Convergence is at fixed order, before using the growing estimates. In the quantitative calculation keep all spatial cutoffs and take inner limits first. At finite truncation the approximants need not equal the low-domain input of the next current. The procedure is legitimate because the limit of each inner commutator, after the smooth support multiplier, represents the exact low-domain vector and the next commutator is continuous in any fixed set of remaining truncations. Support preservation allows the same smooth plateau after every occurrence. Constants from expanding the fixed local actions and multipliers cost at most an exponential in n. The final sharp output projection may be retained on each product as a bounded linear operator.
- Lines 627–691. A surviving nested commutator has a causal predecessor path through its earlier boxes to the initial word. A temporal index occurs at most twice on such a path. Intervening common translation ranges are disjoint, including the initial interval before the first current. This gives radius `O(n(n+J))` for every center. The bound counts all spatial choices directly, so no product of predecessor counts or additional factorial is implicit. Locality is applied before expanding the brackets. The expansion contributes at most `2^b` terms and leaves the original word in one central block with common translation. Spatial volume costs `3(n+l)` powers and polynomial coefficients at most `2n+l`. These add to `5n+4l`. Maximize the cost after reserving half the exponential for independent integrations. Since `5n+4l≤9n`, this gives `C^(n+1)n^((σ+1)(5n+4l))`. The bounds `n^n≤e^n n!` and `n^l≤e^n l!` give precisely (4.3), including l=0. No constant implicit here depends on n,l or the order of the binary string.
- Lines 695–742. Inserting the estimates costs `(n!)^(2p(σ−1)+5(σ+1)−1) (l!)^(4(σ+1)−1)`. Bounding l! by n! and summing the binary strings recovers `9(σ+1)+2p(σ−1)−2`. Choose σ first, then the larger target exponent, then a fixed γ with the factorial conversion loss affordable. No uniformity as γ tends to zero is needed. Replacing an arbitrary compact smooth multiplier by a fixed Gevrey plateau uses the spectral theorem only at the initial vector. The annular 00 polarization contributes a lower bound by the desired `s^(−2)dρ₂` without cancellation by the positive scalar contribution.

## Independent finite tests

For the scalar radial operators below the potential cancels from the integrated current pairing. The script compares that pairing after one integration by parts with both square-completion formulas on a test flat at both endpoints. The largest observed relative discrepancy was 3.11e−14 in 18 parameter cases. The opposite sign always failed. Enumeration also checked the extra denominator estimate on 32,766 binary strings and the factorial budget on a parameter grid. These tests are diagnostics, not substitutes for the analytic bounds.

```python
from math import exp, sqrt, factorial, log
from itertools import product
# Three continuum forms of Lemma 2.1 on smooth packets flat at both endpoints.
# A=s d/ds+1/2, R=(1/2)d/ds (s d/ds)+sin(s).
def compare(gamma,j):
    m=(1-gamma)*j
    q=m+gamma/2
    values=[0.]*4
    for i in range(1,16384):
        s=i/16384
        u=1/s**2-1/(1-s)**2
        v=-2/s**3-2/(1-s)**3
        # f'/f=u, f''/f=u²+v, f=exp(-1/s-1/(1-s)).
        A=s*u+.5
        Ap=s*(u*u+v)+1.5*u
        W=exp(-2/s-2/(1-s)-2*q*log(s)+q*s**gamma)
        r=q*(gamma*s**gamma-2)
        rr=q*gamma**2*s**gamma
        # Integrate the LHS once by parts before sampling of interior points.
        values[0]+=W*.5*s*(A*u-Ap)
        values[1]+=W*(A*A-.25*(r*r+rr))
        values[2]+=W*((A+.5*r)**2+.25*rr)
        values[3]+=W*((A+.5*r)**2-.25*rr)
    ref=values[0]
    assert ref>0 and max(abs(z/ref-1) for z in values[1:3])<2e-11
    assert values[3]<ref
    return max(abs(z/ref-1) for z in values[1:3])
print('largest relative discrepancy',max(compare(g,j) for g in (.03,.1,.24) for j in (1,2,4,9,16,32)))
k=0
for n in range(1,15):
    for eps in product((0,1),repeat=n):
        extra=1
        for i,b in enumerate(eps):
            if b:extra*=n-i
        assert extra>=factorial(sum(eps))
        k+=1
print('denominators',k)
for sigma in (1.001,1.01,1.1,1.9):
    for p in (0,4,25,100):
        for n in range(1,30):
            for ell in range(n+1):
                expected=9*(sigma+1)+2*p*(sigma-1)-2
                got=(2*p*(sigma-1)+5*(sigma+1)-1)+(4*(sigma+1)-1)*ell/n
                assert got<=expected+1e-11
print('factorial budget passed')

```
