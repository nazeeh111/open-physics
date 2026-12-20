# Review of *Small thermal energy differences and the vacuum threshold*

**Decision.** Accept the conditional upper bound on the decay rate and its exclusion of the stronger mesh estimate. Retire the double lower limit in *Clover correlations*, Corollary 6.1, as a route to a gap on these joint hypotheses. Keep the normalized vanishing test and the open problem of proving a positive decay rate in the physical period. I found no counterexample satisfying all the hypotheses. No estimate here establishes a Wilson gap.

This review uses packet `1efd65e95167b59a9dd0403212b276837b951df62a2ba273c6d5a434b1a99d20`, verified against the current files. Line numbers without a filename refer to `thermal-edges.tex`, SHA-256 `c41e4fc775874d20eec18ca31d7e9fdeb883c4827dfe7fe3fe257c3934c33f3e`. The other papers are inputs in their stated ranges. In particular I take the ordered-vector attachment and domain results from `ordered-fields.tex` conditionally. This review does not certify their upstream formal development.

## What is measured

The energy variable is the signed difference of the **row energy minus the column energy** of the marked kernel. The initial state of a positive transfer is its column. The two cutoffs are removed with the mesh first and the period second, on the same refinement throughout. The observable is the filtered mass divided by the whole reflected pair. For fixed $g>0$ the question is how fast this fraction can disappear per unit period, including on a favorable subsequence.

The argument requires two independent implications.

1. The periodic data and the entire limiting word family give $\alpha(g)\le b_{J,\chi}(g)$ in every supported phase. The right side tests the **input** energy of a positive transfer in $(0,g)$.
2. With the matched physical fields and translation charge, $b_{J,\chi}(g)$ is zero if the vacuum vector has spectral weight in that interval and equals $m_\chi$ otherwise.

Neither implication identifies the rate with the mass in general. The bound $\alpha(g)\le m_\chi$ allows a zero rate in a massive theory. A positive rate for one $g$ would give a positive lower bound on the threshold in each physical phase covered by the same hypotheses.

Since $0\le f_g^2\le e^{-8}$, the rate is nonnegative. With all phases physical take the infimum of their upper bounds. The definition of the limsup then gives $W_p\ge e^{-(m_*+\epsilon)P_p}$ eventually for each fixed $g,\epsilon>0$. The infimum need not be attained. For a phase with $m_\chi>0$ any $0<g\le m_\chi$ makes $b_{J,\chi}(g)=m_\chi$. If $m_\chi=0$ all these input thresholds are zero. This verifies the supremum statement at lines 211–223.

## Findings and decision criteria

| Severity | Evidence and effect | Observation that settles the issue |
|---|---|---|
| Decisive for the earlier proposal, resolved | Lines 137–183 and 979–1039, `clover-section.tex` 1000–1020. An infinite subsequence of zero inner ratios would force an infinite rate. A single tested physical phase has a finite threshold. | Thus every sufficiently late fixed period has **positive** inner ratio. Its size may depend arbitrarily on that period. The calculation below gives divergence for every $\delta>0$. |
| High if dropped, covered by the stated inputs | Lines 254–261, 388–416 and 897–925. Bounds at each fixed number of marks do not give the required alternating trace estimate at $P/(2r)$ marks. | The individual reflected root bound uniform in the period, with a chessboard inequality on distinct occupied cells, supplies this exact power. The extra-sector control below fails it while preserving all fixed limiting words. |
| High if dropped, explicit dependency | Lines 280–348 and 941–975. An attachment for vacuum pairs alone would leave all excited-to-excited transitions undetermined. | The same unitary must identify the heat operators, bounded-energy tensor forms, translations and smeared word matrix elements, and give the compact-word commutator. These are the separate inputs in `ordered-fields.tex` 333–436, 438–548 and 579–632. The deletion test below shows the loss without the charge law. |
| Low, presentation | Lines 388–432 and 934–939, 979–1024. The common strip for the two endpoint lags needs a stronger margin than just $r<t$. | Choose $r=a_j<t-2\rho$ with $2(b_0-b)>4\rho$. This is possible for the stated $8\rho<t$ and late periods. Empty padding leaves the pair weights unchanged. |
| Low, dependency clarity | Lines 269–272, 952–955 and 1016–1024. Nonconstancy of the designated stress **trace** ensures a nontrivial complement. Positivity of the **mixed component** pair has its own role. | The ordered positive mass is explicitly assumed. In the Wilson specialization `binary-stress.tex` 694–700, 746–752 and 777–782 give the mixed-component justification under the separate Ward hypotheses. I give a further check using locality below. |

## Verification of the analytic argument

### Trace, growth and the heat on the input

At lines 367–386 a positive-mode eigenvalue $\lambda_i$ obeys $\lambda_i^{P/h}\le Z$. Consequently $G_i\ge0$, $\operatorname{Tr}S_P=1$ and $\|S_v\|_{P/v}=1$ for $0<v\le P$. The common shift $(\log Z)/P$ drops out of all differences. The two inserted widths and both empty gaps add to $P$, so the normalized trace contains exactly one factor $Z^{-1}$. An empty interval on each side kills the null modes. For the alternating product itself use the whole-space norm before compressing.

With $w=2r$, $q=P/w$ is an even integer. Alternating $q$ copies gives $\operatorname{Tr}(D^*D)^{q/2}$. The root after taking the power $1/q$ has the required uniform bound. On the Wilson family choose one fixed level for each letter, fine enough for its registered grade and location. The time centers $(2k+1)a_j$ occupy distinct cells of side $a_j$. All other cells carry one. The signed cell orientations and conjugates form a finite list. The bounds in `clover-section.tex` 590–616 and 724–745 cost at most $C_j^q$ for this list of $q$ marks. This uses no fixed-arity comparison for a growing product. For a word with several separated letters one splits it into small slabs and positive gaps. The reciprocal Schatten exponents add to $L/P$.

In lines 420–455 and `binary-stress.tex` 336–354 the measured weight is $|D_{ij}|^2 e^{-2bG_i-2(b_0-b)G_j}$. Multiplication by $e^{2b(G_i-G_j)}$ leaves $|D_{ij}|^2e^{-2b_0G_j}$. Thus the small endpoint is $\|D_f S_{b_0}\|_2^2$. Choosing $f$ with support compactly inside $(0,g)$ makes $f/f_g$ bounded. No division by the flat zeros of the bump is needed. The same letter multiplied by the Wick factor $i$ preserves the reflected weight.

### Independent derivation of the decisive inequality

Here is a direct check of lines 457–507 which avoids interpolating dual Schatten exponents. Work first in finite spectral compressions and write $W=V|W|$. Put $\theta=u/b_0$, $c=1/(1-\theta)$ and consider

$$
 F(z)= S_{b_0z}D_f^* S_{cd(1-z)} V |W|^{c(1-z)} S_{cv(1-z)} .
$$

On the kernel of $|W|$ keep the power zero even at the boundary. At $z=\theta$ this is the desired product. On $\operatorname{Re}z=0$ the Hilbert–Schmidt norm is bounded by $\|D_f\|_{P/w}\|W\|_{P/L}^{c}$ by Hölder, since $w+c(d+L+v)=P/2$. The exponent of the absolute-value factor is $P/(cL)$. On $\operatorname{Re}z=1$ the right factors are contractions and the bound is $\|S_{b_0}D_f^*\|_2$. Pair against any fixed Hilbert–Schmidt unit matrix and apply scalar three-lines. Squaring yields

$$
 \|S_uD_f^*S_d W S_v\|_2^2
 \le \|D_f\|_{P/w}^{2(1-\theta)}
       \|W\|_{P/L}^{2}\,
       \|D_f S_{b_0}\|_2^{2\theta}.
$$

The endpoint norms cannot grow under spectral compression. At $\theta$ one passes to the limit by strong convergence of the compressed product and lower semicontinuity of the Hilbert–Schmidt norm. In particular the exponent on $U_{p,N}$ is $u/b_0$ and the constant stays bounded independently of $u$. This recovers the coefficient one on the mass since $P/b_0\to2$ and a squared vacuum norm has heat exponent $2u$.

### Both limits and every character

Lines 513–533 use the endpoint readings at $\pm\delta$ for tightness of finite positive measures and uniform integrability at strictly interior lags. Laplace uniqueness follows by continuation in the strip and Fourier uniqueness. This first gives a measure at each late fixed period. The limit $M_p\to M>0$ makes the logarithmic test well defined after finitely many periods.

The two interior marks in lines 535–631 are essential. In the squared norm, the conjugated Fourier weight belongs to the translated adjoint. The three complex empty lengths are $d-iz,2u+iz-iz',d+iz'$. Their real parts remain positive and sum to $2d+2u$. The trace estimate is independent of the real translations and of the regulators. Spectral truncation gives holomorphy by local boundedness and pointwise Schatten convergence. At purely imaginary grid arguments these expressions are whole Euclidean words. A dense Cartesian grid is a uniqueness set by applying the one-variable identity theorem twice. Compactness of the closure of the bounded holomorphic family and injectivity of grid restriction into a Hausdorff product give a continuous inverse on its image. Thus the character dependence extends from grid words to the full strips, even without a metric on the character space.

For $0<a<\alpha$ use a subsequence with $W_p\le e^{-aP}$. At each selected period the inner limit permits $|U_{p,N}-U_p|\le e^{-aP}$, together with convergence on an increasing finite set of word tests and all needed root bounds. The resulting upper limit of $U_{p,N}^{u/b_0}$ is at most $e^{-2au}$ for each **fixed** $u$. No moving-lag convergence was assumed. Normal families and Fourier domination identify the left side with the average of squared norms. The mesh choices may vary with the fixed test since each limiting assertion concerns the same given vacuum data.

At lines 633–672, polynomial approximation in $e^{-2E}$ with zero constant term gives continuous character evaluation of any compactly supported continuous spectral test. If the measure of $[0,a)$ in one tested vector were positive, some $a'<a$ and a nonnegative continuous test supported in $[0,a']$ would have positive integral. Full support yields an average $c>0$, giving $ce^{-2a'u}$ for every integer $u>0$. This contradicts the uniform upper bound as $u\to\infty$. It handles atomless measures, an atom at zero and a selected character of zero probability. Totality of the word vectors and dense range of the fixed heat operator then give the operator identity after taking adjoints.

### Physical threshold and the charge

Lines 681–754 work on compact energy rectangles. For two strictly separated subintervals in a band shorter than $g$, a smooth filter can equal one on every difference between them. Finite-valued spectral approximations converge in norm on these bands. Fourier domination gives the exact filtered block. Invertible heat factors there give independence of $r$. Hermiticity supplies the reversed block. Approximating a cut by separated intervals with the cut point retained on one side gives energy commutation without dropping atoms.

For distinct four-momenta with equal energies, a small boost along their spatial difference separates their energies. Slightly enlarging the original band keeps both transformed neighborhoods inside a band of width less than $g$. Conjugating the zero block back fixes its exterior spectral projections. Only the finite tensor coefficients now depend on the Lorentz transformation. Real analyticity on the connected group gives the zero block at the identity. A finite rectangle cover, partition of each compact factor and inner approximation for each exterior vector's scalar spectral measure give commutation with all joint projections. No analyticity of sharp spectral projections is needed.

At lines 760–812 the absence of vacuum weight in $(0,g)$, zero mean and a simple vacuum put the vacuum form above or at $g$. The charge test has multiplier bounded by $C_k R^3(1+RE)^{-k}$. The polynomial cut bounds summed over unit bands give $\|Q_R\Omega\|=O(R^{-M})$ for arbitrary $M$. For $|s|\le R/4$ the time test and translated compact word fit the spatial plateau for large $R$. The term moved past the word is bounded by this rapidly decreasing vacuum norm times a polynomial in the translation parameters. For $|s|>R/4$, temperedness bounds the original matrix element polynomially including in $R$, and Schwartz time averages kill the tail. This justifies the weak limit on the filtered word family without assuming that sharp projections preserve the word domain.

Translations fix $J_I$. Thus the restricted charge equals $R^3(\int c)J_I$ as a form on the band. Finiteness of the weak limit on the dense interior tests forces these matrix elements of $J_I$ to vanish, hence also those of $P_1$. Boundedness on bounded energies, exhaustion by short open bands, rotations and a small boost off the positive rest axis exclude the entire open interval $(0,a)$. This proves the upper bound $a\le m_\chi$. The converse for $a=m_\chi$ uses the vacuum test alone when $\nu_r((0,g))=0$. If that interval has positive mass, one compactly supported filter detects it and $b_J=0$. The endpoint $g$ is excluded from the test.

A check on denominator positivity is available when the matched stress is local relative to the total compact words as in `ordered-fields.tex` 556–560. If $B_r\Omega=0$, invert the heat on bounded intervals to get $J(f)\Omega=0$ for compact tests. For any compact word $A$ and word $y$, the function $\langle J(f)^*y,U(x)A\Omega\rangle$ vanishes for an open set of translations by spacelike separation. Along each future timelike direction it extends boundedly to the upper half-plane by the cone condition and is continuous at the real edge. Reflection through a zero interval and uniqueness give vanishing along that entire line. Successively extending an open set along four independent such directions covers spacetime. Hence $J(f)A\Omega=0$ for every such word. The charge law would force $P_1A\Omega=0$ on a total set, impossible by rotations, boosts and nontriviality. The heat-smoothed point pair is therefore nonzero and full support gives positive average.

## Wilson comparison and the old power target

Lines 868–975 retain the same group, representation, penalty, family, period refinement and field realization. The fixed-list inputs here are `adjacent-energy.tex` 305–365 and `binary-stress.tex` 561–602. The first-difference argument treats coincident spatial coordinates at separated times. The comparison to `circumference.tex` concerns the alternating trace. Its momentum-restricted, halfway-period bounds at 1732–1787 do not furnish a strict small-transfer upper bound for the present event.

Use the 44-link conditional event in `clover-section.tex` 169–181 and 1091–1163, distinct from the simple sign on 40 links in `binary-stress.tex` 213–225. On a common strip the inserted kernel of the sign is half the clover kernel. Marginalizing the weighted total variation bound preserves it. The polynomial result in `binary-stress.tex` 381–462 applies on the **entire signed axis** for $n_N\to\infty$, $n_Nh\to0$. Its weighted sup error, the two endpoint moments and the weighted measure comparison imply at each late fixed period

$$
 4 A_{p,N}^2 Q_{p,N}(g)\longrightarrow U_p,\qquad
 4 A_{p,N}^2 B(0)\longrightarrow M_p>0 .
$$

The real polynomial is squared before integration. Summing fixed-lag errors against its growing coefficients would give no such control. At fixed $p$ the quotient thus tends to $W_p$. Since $|A_{p,N}|=h^{-4+o(1)}$, $B(0)=h^{8+o(1)}$. For every sufficiently late $p$, $W_p>0$ by finiteness of $\alpha$. For any $\delta>0$ and all sufficiently fine meshes at that $p$,

$$
 h^{-8-\delta}Q_{p,N}(g)
 \ge \tfrac12 W_p\,h^{-8-\delta}B(0)
 \ge c_p W_p h^{-\delta/2}\longrightarrow+\infty .
$$

This proves exactly the iterated exclusion. It says nothing comparable about a prescribed diagonal, a shrinking interval, or a different power test on another observable. Even a very small nonzero $W_p$ suffices. Under the separate Ward comparison, zero **outer** limit of the normalized ratios still implies $m_\chi\ge g/2$. Positive rate would in addition imply $m_\chi\ge\alpha(g)$.

## Independent control with no excited eigenvectors

Run `python3 -B thermal_edges_audit.py` from its directory. The control uses only the Python standard library. Its finite arithmetic tests the spectral argument through the phase step. No relativistic charge is assigned to this model.

Use $P$ phases $x=k/P$, $1\le k\le P$, with $P$ band coordinates $y=j/P$, $1\le j\le P$, and $2^P$ identical copies of the direct sum. In units of $\log 2$ the energies in a phase are a single vacuum and three bands $7+y$, $3+x+y$, $4+x+y$. Use the exact heat transfer on every mesh. The Hermitian $J$ exchanges the vacuum with the uniform unit packet of the first band and swaps the other two bands at fixed $y$. A separate letter sends the vacuum to the uniform upper packet. Include adjoints and the phase coordinate times the identity. In the limit $x$ is uniform and each band is $L^2([0,1],dy)$. Heat translates of the packets generate dense subspaces by polynomial approximation in $2^{-y}$. Applying $J$ also reaches the lower band. Fixed word limits follow by Riemann sums, with the exterior heat suppressing the excited trace by an exponential times a polynomial in $P$. All letters are contractions. The phase $x=0$ has zero probability and is absent from every finite list.

Take $t=2$, $r=1$ and $g=2\log 2$. Write $s=1-2^{-P}$ and $I(z)=\int_0^1 2^{-zy}\,dy$. Before trace normalization and after canceling the identical copies the weight at $+\log 2$ is $2^{-4-3P}s^2$. The reversed weight is smaller by $2^{8-P}$. The vacuum channel contributes asymptotically $P\,2^{-28}I(4)$ to the denominator. Therefore

$$
 P\,2^{3P} W_p \longrightarrow e^{-8}2^{24}/I(4),\qquad
 \alpha=3\log 2=\inf_x b_{J,x}.
$$

The added copies shift the bottom of $G$ by $\log 2$ relative to the single-copy calculation. The rate is unchanged. Neither the upper transition edge $4\log 2$ nor the vacuum pair edge $7\log 2$ gives this rate. With a filter equal to one at $\log 2$ and supported inside the tested interval, $u=d=1$ and the auxiliary letter padded by one step on each side, the limiting interior squared norm is $2^{-36}I(10)^2>0$. The vacuum pair alone gives zero filtered mass.

| Period | Measured rate divided by $\log 2$ | Scaled ratio divided by its limit | Interior norm squared divided by its limit |
|---:|---:|---:|---:|
| 16 | 2.365654 | 1.091839 | 0.638373 |
| 64 | 2.874154 | 1.021977 | 0.896478 |
| 256 | 2.976443 | 1.005435 | 0.973228 |

The program checked five periods against closed expressions, including the normalized alternating trace at exponent $P/2$. The separate supplied `thermal_edges_check.py` also passed, with 30 transfer cases and 147 boost tests. The limiting formulas above follow analytically.

The independent model also clarifies the direction of the bound. In the paper's perturbed four-level example at lines 1064–1086 the tensor spectator flips a different index from the original observable, so the two sets of nonzero entries cannot cancel. Its filtered term is of order $P^{-2}$ while the denominator tends to $e^{-2tM}>0$. Every word with a spectator insertion vanishes in the limit at fixed arity. The surviving cyclic space sees only the vacuum and $M$. This disproves a converse from a gap in that limiting space to an exponential rate under mere moment convergence.

### Attempts to defeat the implications

- **Lose phase continuity.** Change the lower and upper bands only at $x=0$ to $1+y,2+y$. The phase average and every finite trace remain unchanged, yet $b_{J,0}=\log 2<\alpha$. The auxiliary word's heat norm is now discontinuous there. This shows why full support alone would fail.
- **Lose the charge.** Delete the band swap and include a second auxiliary letter creating the lower packet, to preserve totality. The vacuum pair and physical-space energy labels of the operator model remain unchanged. The positive filter sees nothing at any period and $b_J=\alpha=+\infty$ despite a finite lower threshold. This isolates the need for the second implication. The four-level example at lines 1043–1086 also correctly distinguishes its ambient threshold from the cyclic threshold $M$ in the perturbed example.
- **Lose the growing root bound.** Add a separate scalar sector with energy $P\log 2$ and observable $2^{3P}$. Its trace contribution with $k$ insertions is $2^{-P^2+3Pk}$, negligible at every fixed $k$. At $k=P/2$ the unnormalized root is $2^P$. A partition normalization of polynomial size, or the identical copies used above, cannot absorb that growth. This defeats the proposed substitution of fixed-word bounds for the root estimate.
- **Change the limit order.** For synthetic scalars $B=h^8$ and $Q=B W_p$ with $h=3^{-N}$, the scaled $h^{-9}Q$ diverges at fixed $P$ yet tends to zero for $N=P$ since it is of order $(3/8)^P/P$. This isolates the order of the limits. These scalars do not model the finite polynomial error on a Wilson diagonal.

The decisive observation remains the eventual strict positivity of each fixed-period inner ratio. The unresolved part is any positive lower bound on its decay rate for the actual Wilson family.
