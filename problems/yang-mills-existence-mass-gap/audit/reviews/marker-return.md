# Independent review of the fixed-box and polynomial-marker arguments

I reviewed packet `d77417da68a6ef8a9042d4d5a281eab1e578bc568809fe695d731413cd242c41` with `stack+ review show` and its four entries via `--file`.

- `work/reviews/requirements.md` sets the P12 standard.
- `work/phase/marker-cost.tex` is the artifact. All unqualified line numbers below refer to this pinned version.
- `work/phase/marker_cost_check.py` is the finite check.
- `open-physics/problems/yang-mills-existence-mass-gap/paper/phase-threshold.tex` supplies the prior construction, limit order and comparison model.

## Intended result and verdict

The first result prepares finitely many prescribed undifferenced correlations to any fixed absolute tolerance using one normalized mixed-space vector supported in an arbitrarily small fixed open box. The second rules out compact families of such normalized vectors when matching all data and fixed lags at a character of zero probability. The third optimizes the decay exponent in a separate model. It uses the degree of a polynomial in a conserved coordinate.

**No high-severity defect found in those three results under the stated OS inputs.** The phase preparation selects a state for finitely many tests. It supplies no strict rate for an expanding Wilson family, no general lower gap and no new Yang–Mills finite-energy witness. The distinction in lines 16, 68, 93 and 179 is important. The previous paper's lines 109–121 still require a dense physical family, a nontrivial positive-energy sector and matching at the growing endpoint. I found two places to make the scope of the argument more explicit.

## Findings

**Moderate for lattice implementation, lines 67–68.** The Wilson matching paragraph suppresses the choice of grid displacements. The cited [ordered convergence](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Extraction/Limits.lean#L24-L35) applies to each fixed test. An arbitrary real shift need never be an integer number of time steps. For example, with spacing the reciprocal of an odd integer as in [the schedule](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Lattice/Scale.lean#L28-L60), even a shift of one half in schedule units is never exact. Rounding afresh on each finer mesh produces a varying test. The earlier paper's lines 71, 106 and 109 give the remedy. Choose lags, widths and shifts on the dense union of even grids, and hold them fixed within a stage. For any prescribed nongrid continuum target, choose a nearby grid displacement first by strong continuity, budgeting its error for the finite list. A decisive check is that all three displaced words are exact translates at every sufficiently fine mesh of that stage, both thermal arcs fit, and the combined error meets the chosen endpoint tolerance. The continuum theorems do not require this qualification.

**Low, lines 27 and 57–62.** The factorization by consecutive slabs uses the ordinary OS permutation symmetry of distinct Euclidean insertions. The input list leaves it implicit. In the pinned setting [the Schwinger construction](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/OS/Schwinger.lean#L52-L66) uses the permutation law, and [the phase certificate](https://github.com/yang-mills-group/YM/blob/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM/Phase/Mixture.lean#L136-L148) gives each phase its hierarchy. State that simultaneous permutation of distinct points and their labels leaves the OS vector unchanged, or directly assume totality of chronologically ordered words. To check, pair an out-of-order word and its sorted version with any reflected test word. The two Gram values agree by symmetry, which proves equality by totality. Continuity then covers distinct points at equal times.

## Checks of the argument

- **Spectrum and identification, lines 27–44.** At [the pinned YM revision](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM), I checked the relevant declarations in `Spec/Closed.lean` 19–26, 45–76, `EveryPhase/Pack.lean` 117–132, `EveryPhase/Extension.lean` 51–80, `Next/BOUNDARY/Core.lean` 198–209 and `Fields/System.lean` 124–135. The attachment at the designated character recovers the selected spaces. Surjectivity plus the spectral projection identity carries the cone to the full phase OS space. `Heat/Lift.lean` 50–61, 101–114 and `EveryPhase/Projection.lean` 44–50, 94–100 provide the joint translations and heat calculation. The mixed cone argument uses continuous phase moments bounded by the phase norm squared at zero lag. This gives an integrable uniform bound for Fourier inversion with a compactly supported smooth multiplier. Nonnegative product tests on a countable cover of the cone complement suffice.
- **Fixed box, lines 46–65.** `OS/Schwinger.lean` 79–99, `Hilbert/Kolmogorov.lean` 34–38, `OS/Slabs.lean` 101–156 and `Phase/Mixture.lean` 46–91, 113–117 give the word, slab and character identities. The positive gaps absorb every local derivative of the joint spectral multipliers. The totality argument needs only local analyticity and connectedness of the strict-order domain. The cited [Quantization Domains](https://arxiv.org/abs/1304.6138) addresses related cyclicity. Compressing the whole product keeps internal propagation. A continuous bump of positive squared integral exists by full support. Both input vectors have norm one, so the two terms in the perturbation cost at most twice the product of operator norms times the vector error. The separate integration variables for reflected words keep tests away from coincidences as required by `Euclid/Test.lean` 17–35.
- **Loss of compactness, lines 72–93.** Testing two empty slabs yields a positive total heat time, forcing every weak subsequential limit into the mixed ground space. For each centered slab the squared norm uses lag twice the smoothing time. Take the sequence limit for each fixed smoothing time before letting it grow. Unique selected ground, cyclicity of the mixed ground representation and zero measure of the singleton force a zero weak limit. Finite-dimensional bounded labels, fixed compact support and positive within-word separation give precompact elementary vectors. The variation bound extends finite nets to the sums. This argument requires the full undifferenced tests.
- **Degree law, lines 97–163 and 179.** I checked [DLMF Table 18.3.1](https://dlmf.nist.gov/18.3#T1), [Table 18.9.2](https://dlmf.nist.gov/18.9#T2), [18.12.13](https://dlmf.nist.gov/18.12#E13) and [18.14.1](https://dlmf.nist.gov/18.14#E1). The Laguerre norm and Jacobi row bound are correct. The tail comparison is uniform only below the critical ratio, exactly where used. The coefficient estimate has its maximum exponential factor at the negative radius. The positive saddle curvature parameter is \(r(1-r)/(1+r)^3\), bounded away from zero for each fixed interior ratio. The endpoint Legendre estimate costs a polynomial factor and yields the stated \(1/[8(n+1)^4]\) lower-bound constant after excluding the first half-mass interval. Monotonicity and the slowly increasing subcritical degrees handle equality at one quarter without a uniform saddle assertion there. The zero-ratio case and the critical power-marker ratio of one half agree with the previous paper's lines 122–132. The anchor denominator is between one and two.

## Independent finite check

I ran the pinned script with assertions enabled and reproduced every stated bound in lines 166–177. I also checked the actual moment matrix directly with rational intervals. For the specified lag, shift and degree, the following stricter brackets hold.

| Quantity | Strict lower bound | Strict upper bound |
|---|---:|---:|
| Minimum | 3.5625780e-101 | 3.5625781e-101 |
| Normalized Laguerre value | 4.7155414e-101 | 4.7155415e-101 |
| Normalized power value | 2.4164620e-83 | 2.4164621e-83 |

The code below ran with Python's standard library. It encloses the moments of \(x^j e^{-tx}\) on the unit interval by integration by parts, then applies the second difference to the three moment sequences. For a candidate bound \(d\) the matrix has entries \(\mu_{i+j}-d/(i+j+1)\). Every interval endpoint is an integer in units of \(10^{-340}\). All 49 positive pivots certify the lower bound. The first 48 positive pivots and a strictly negative final pivot certify the upper bound. The displayed witness checks use the very same intervals and exact unweighted norms.

```python
from fractions import Fraction as F
from math import factorial

n, S = 48, 10**340
def ceildiv(x, y):
    return -((-x) // y)

def moment(t):
    q = 1100
    a = p = 1
    for k in range(1, q+1):
        a *= t
        p = k*p + a
    # p / q! is the partial sum for exp(t). The omitted ratios are at most r.
    r = F(t, q+1)
    assert 0 < r < 1
    upper = (p + a*r/(1-r)) / factorial(q)
    e = S*upper.denominator // upper.numerator
    E = ceildiv(S*factorial(q), p)
    assert e <= E <= e+2
    low, high = (S-E)//t, ceildiv(S-e, t)
    out = [(low, high)]
    for j in range(1, 2*n+1):
        low, high = (j*low-E)//t, ceildiv(j*high-e, t)
        out.append((low, high))
    return out

mu = [(a-2*B+c, A-2*b+C) for (a,A),(b,B),(c,C)
      in zip(moment(256), moment(257), moment(258))]

def pivots(d):
    v = d*S
    assert int(v) == v
    v = int(v)
    data = [(a-ceildiv(v,k+1), b-v//(k+1)) for k,(a,b) in enumerate(mu)]
    M = [[data[i+j] for j in range(n+1)] for i in range(n+1)]
    for k in range(n+1):
        q, Q = M[k][k]
        assert q <= Q
        if Q < 0:
            return k
        assert q > 0
        for i in range(k+1,n+1):
            a, A = M[k][i]
            for j in range(i,n+1):
                b, B = M[k][j]
                v = (a*b, a*B, A*b, A*B)
                L, H = min(v), max(v)
                x, X = M[i][j]
                M[i][j] = (x-ceildiv(H, q if H >= 0 else Q),
                           X-L//(Q if L >= 0 else q))
    return n+1

assert pivots(F(35625780,10**108)) == 49
assert pivots(F(35625781,10**108)) == 48

def check(p, a, scale):
    s = [0]*(2*n+1)
    for i, x in enumerate(p):
        for j, y in enumerate(p):
            s[i+j] += x*y
    norm = sum(F(x,k+1) for k,x in enumerate(s))
    lo = sum(min(x*u,x*v) for x,(u,v) in zip(s,mu))
    hi = sum(max(x*u,x*v) for x,(u,v) in zip(s,mu))
    assert a*S*norm < scale*lo <= scale*hi < (a+1)*S*norm

# Integer coefficient vectors for k! L_k^(2)(256 x).
p, q = [1], []
for k in range(n):
    r = [0]*(k+2)
    for i, x in enumerate(p):
        r[i] += (2*k+3)*x
        r[i+1] -= 256*x
    for i, x in enumerate(q):
        r[i] -= k*(k+2)*x
    p, q = r, p
check(p, 47155414, 10**108)
check([0]*n+[1], 24164620, 10**90)
print("All interval checks passed.")
```

**Limits of review.** I inspected cited source interfaces and selected derivations at that revision. I did not compile the Lean development, repeat the assessment of the underlying Wilson construction, or establish the missing infinite-volume infrared estimate. The new interval check concerns only the specified comparison model. No manuscript or checker edits were made.
