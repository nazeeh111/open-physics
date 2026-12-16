# Chords of the thermal pressure

Stack+ packet c0872ea0176b117424cb3fb024d9886c8b76a9ba11bc5da5a2c05f20eeaff2e7 verified under work/infrared-resume at angular-ground.md SHA-256 4939c4a144aed46294986d89e32f08769720ac281063798ebee52fcad3759b4f. The discrete and integrated pressure implications pass with the following refinement. I have not checked the independent SU(2) determinant asymptotic here.

## Normalization and the step count

Put $C=\log W(P)$, $H(t)=P^{-3}(\log W(t)-C)$, $p(t)=H(t)/t$. On $0<t\le P$, $-t^2p'(t)=H(t)-tH'(t)$ is nonnegative and nonincreasing. In terms of unscaled Gibbs entropy it equals $P^{-3}(S(t)-C)$. With $q=15/13$, $c=20/13$, one has $q^3<c<q^4$. The chord condition at $T=q^j$ is exactly
\[
                 p(qT)-p(cT)\le(35/64)d_j .
\]
The earlier two-step estimate follows. There is a stronger three-step estimate because p is convex in the reciprocal length. The fraction of the drop at the last partial step obeys
\[
 p(q^3T)-p(cT)\ge\kappa d_{j+3},\qquad
 \kappa=\frac{q^{-3}-c^{-1}}{q^{-3}-q^{-4}}=\frac{15}{1352}.
\]
Thus at each good step $d_{j+1}+d_{j+2}+\kappa d_{j+3}\le (35/64)d_j$. On all steps $0\le d_{j+1}\le q^{-1}d_j$ follows by comparing the two integrals of $-p'$ after scaling by q. Also $d_j\ge(1-1/q)p(T)$ by monotonicity of H.

Choose $s+s^2+\kappa s^3=35/64$, $s>0$. Set
\[
 z_j=(1+s+\kappa s^2)d_j+(1+\kappa s)d_{j+1}+\kappa d_{j+2}.
\]
Then $z_{j+1}\le s z_j$ on good steps by substitution, and $z_{j+1}\le z_j/q$ always. Consequently $H(q^m)\le C' z_0(qs)^{G_m}$, with $G_m$ the number of good steps below m. The threshold is $3\log q/[-\log(qs)]$, approximately $0.541625$. The corresponding two-step value is approximately $0.542279$. For each of the cofinally many fixed m with limsup fraction strictly above threshold use cofinal P and then cofinal cutoff indices with the finite list passing that strict count, taking $P>q^{m+3}$. The constants in $z_0$ are uniform by the stated initial bound. These subsequences suffice for the iterated lower limit at each fixed $q^m$ before taking $m\to\infty$. This beats the all-times lower bound on that subsequence. If a lower approximation $C'\le C$ is used instead for the subtraction, the chord changes by $(C-C')(35+64/c-99/q)/(T P^3)$, whose coefficient is $-46/5$. Hence good steps for the lower subtraction are already good for the true one.

The sharper threshold is attained as a limsup by scalar profiles with the stated monotonicity and a cubic lower bound. Take $d_0=1$ and ratios $d_{j+1}/d_j$ equal either to s or to $1/q$. Write $p(q^j)=\sum_{k\ge j}d_k$ and interpolate linearly in $1/t$. Then $H=tp$ is continuous piecewise linear, nonnegative and nonincreasing by the geometric tail estimate, and convex by the ratio bound. An s-run gives good steps except possibly its last two. A $1/q$ step is bad since $1/q>35/64$. Choose growing blocks of $1/q$ followed by s, with each block having length chosen so that the s-fraction is the threshold rounded down to an integer count. The running fraction never exceeds the threshold and approaches it at block ends. The number of run boundaries per step tends to zero. Since $q^j p(q^j)\ge q^j d_j=(qs)^{\#s}$, $t^3H(t)$ stays bounded below, including between adjacent grid points by monotonicity. This tests the scalar implication only.

## Integrated chord

For any nonnegative nonincreasing H with $p=H/t$, one has $-dp\ge t^{-2}H(t)\,dt$. The positive logarithmic density lower bound of a gapless profile therefore gives $\int^R t^4(-dp(t))\ge c\log R$ on all sufficiently large R. For a single downward jump at t in $-dp$, the contribution to the integrated chord is
\[
      35\int_{t/15}^{t/13}r^3\,dr
             -64\int_{t/20}^{t/15}r^3\,dr ,
\]
with both intervals restricted to the integration range. Away from both endpoints this coefficient of $t^4$ is $(35/13^4+64/20^4-99/15^4)/4<0$. At the upper endpoint, for $13R<t\le15R$ only the positive contribution is shortened. Above $15R$ only a nonpositive contribution remains. At the fixed lower endpoint the loss is bounded on a compact interval. Integration against the positive measure proves the claimed sign and logarithmic loss. One must keep a common profile for all lengths. Pointwise lower limits for different terms cannot be subtracted.

The continuous entropy variant supplied separately by the momentum specialist has the correct sign. For $k'-\lambda k=f$ with zero endpoints, integration by parts gives $Y'+\lambda Y=-e^x\,\mathrm{chord}(e^x)$. The kernel is positive in the interior by the single sign change and the zero weighted integral. The monotone entropy then contributes $Y'\le0$ also outside the good set.

## Controls

Run python3 -IB work/wilson-resume/angular_chord_check.py (SHA-256 0ea686c2f7d619c5671f8232e9a7247c5c05e1d14a06db20403e7e0d53f554cb). Rational checks cover 1,536 switching inequalities, 4,300 truncated single-jump coefficients, the signs, the exact final fraction and a rational enclosure for s.

## Revised angular lemma

I verified Stack+ linked packet 4e44aa5932ead774571ba6981958caf34a9ea6596a15a4edbace19f410d790fd under work/infrared-resume at angular-sharp.md SHA-256 e261c7f629937029619cccf6926a27f98e0004d8ace861ef72d9f83ce47f7478. The discrete recurrence and geometric heat interpretation agree with the computation above. For every fixed budget the initial bound at 1/2 and convexity give a common Lipschitz constant at the positive arguments, on which rounding has $O(a_N)$ cost. An additive error in the contraction of $Z_j$ then vanishes in the inner limit. The lower subtraction from $Z(P)^m/Z(mP)$ differs from $\log W(P)$ by $-\log W(mP)/m\le0$, so its sign test is conservative, including at rounded arguments if the true common reference lengths are used for the coefficients.

In the sharp example put $d_0=1$ and take the ratios $s_i$ positive, increasing to s from below. Every good-step triple of ratios inside block i then gives strict sign. The exponent of $q^{4j}d_j$ first increases in a bad run and then decreases, and the endpoint lower bound follows by the stated floor choice. The relative contribution of transition triples tends to zero. Supporting tangents for the piecewise-linear F can be taken at a dense set of differentiability points. The finite spectrum with $\lfloor\exp(P^3S)\rfloor$ states per tangent contributes at most $(1+n(P))\exp(P^3F(t))$, and each individual active term loses at most a factor two. This proves the lower limit on every fixed time by the supporting envelope. At time P the same upper estimate applies with $F(P)\to0$, so the canonical subtraction vanishes per unit volume. The strict signs on the good-run interiors survive this approximation at every fixed argument. The argument works for the continuous example as well. All sharpness statements concern scalar transfers. For logarithmic derivatives involving Y, a vanishing denominator has to be separated if the test is stated for transfers with no excitations. The nontrivial positive Wilson transfers in the intended application have positive S at $t<P$.

## Final manuscript check

I verified Stack+ packet a99009204699097bfc7e14161f1ae8108dfd7f100964f32c7c18d6a41a239e04 with five ancestors under work/infrared-resume and checked §§2–4 of the current pressure-chords.tex at SHA-256 fd632d9323436ed159943f840dad9dbc947f4cea18f3c563baeaf963428b807f. The geometric recurrence, strict separation of the two thresholds, nonnegative kernel in the continuous proof and all finite power realizations agree with the preceding checks. The use of ratios strictly below the critical root and interval slopes strictly larger than the critical continuous exponent ensures the selected signs survive the finite transfer approximation at each fixed budget. The lower subtraction changes the sign statistic by a nonpositive amount with coefficient −46/5. This also accounts for the positive 46b/(65r) correction to the radial comparison. The fixed-shift second derivative has factor 2+3|ξ|²/t², giving the stated tail power at nonnegative sign. In the integrated estimate the upper endpoint truncates only a positive segment when R<v≤qR and leaves no positive segment beyond qR. The conclusions use the stated radial or density inputs as applicable. They do not establish those inputs for the calibrated Wilson law.
