# Independent review of *Finite-period corrections and vacuum thresholds*

## Decision

The finite-period arguments support the stated **conditional** criteria. I found no counterexample under the printed hypotheses. The finite Gibbs example is genuine. The strip-to-vacuum step uses fixed-lag convergence on a single refinement and positivity at the finite regulators. It does not require a thermal continuum limit with a known real-time field algebra.

The [Jaffe–Witten specification, section 4](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) asks for an axiomatic nontrivial four-dimensional theory, the field identifications, and a finite positive physical threshold for each compact simple group. The manuscript at lines 1369–1401 explicitly leaves the construction as input and the Wilson estimates open.

| Severity and scope | Evidence | Observation that would settle the outstanding point |
|---|---|---|
| Blocking for a mass-gap claim | Lines 632–687 require exponentially accurate comparisons over a growing set of lags with a common physical scale. Fixed-lag convergence supplies the anchors. Lines 1086–1196 give positive, gapped finite systems that hide gapless data. | Establish the one-sided bound for each word on the specified Wilson family with common positive $d,\alpha$, or establish the adjacent-period version for all late periods on the refinement. |
| Blocking for an unconditional use of the shorter test | Lines 882–931 and 1042–1050 require the same continued stress, the real-time field and net assumptions or the three explicit measure bounds, and the late-scale test. The high-energy control below distinguishes uniform bounds from separate bounds in each phase. | Show these inputs on the same physical spaces as the measured clover and prove the dyadic estimate for every sufficiently large scale. A single selected phase only needs the corresponding inputs there. |
| Low, proof clarification | Lines 275–290 allow oscillation of $r(R)/R$ above $\kappa$. The displayed choice of $n$ can then have more than one limiting fraction. | Set $r=\kappa R$ in the linear case, weakening the given bound, or pass to a convergent subsequence of fractions. The printed conclusion holds either way. |

The given linear rate is conservative. The full-strip argument below improves the lower bound under exactly the same hypotheses. This is an additional derivation for review, separate from the pinned manuscript.

## What I checked

Stack+ packet `caf59c7a56073fc314cf97e1e721f36fe589359e5beaf3831a01aa92f27ee424` verified current with no stale entries before and after the tests. I read the snapshot brief and manuscript with `stack+ review show`, checked the matching source (SHA-256 `ef95bf7d56a6a9b076616927dc3149c3206863b3796f1fecdb3a5e4be07673a5`), inspected the other six entries and reproduced `first-check.log` byte for byte. I inspected the ten Lean statements and axiom report. I did not rerun Lean or the PDF build. The Lean statements treat finite algebra, with the analytic continuation, phase identification and charge estimate still external.

I checked the relevant source statements directly at the [companion pin](https://github.com/nazeeh111/open-physics/tree/4ece75d86a05976956ed26971592c24fb8ba4a57/problems/yang-mills-existence-mass-gap/paper) and the [October construction pin](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6/submissions/openai-20261028/submission/YM). I used these statements as inputs at their stated scope. I did not audit the full construction or prove a Wilson convergence rate.

## Interpolation, signs and the threshold

At lines 172–257 the cardinal function equals $B(z)/((z-z_j)B'(z_j))$. For $r_i\ge1/2$ and $|z|\le1/3$, the derivative of its log modulus is at least $9L/16-6>0$. There are exactly $n-j$ negative factors in the denominator product. Thus the coefficient of the difference has sign $(-1)^{n-j}$. For the center-only estimate the last node may coincide with zero and interpolation there is exact. The product estimate reduces to $\binom{n}{j}\binom{n+j}{j}/2$. The two contour terms cost at most $2M|B(u)|/(1-u)$. Since the thermal terms cancel, the resulting expression bounds $C(s_-)-C(s_+)$ from above.

For a positive mass on $[a,b]\subset(0,\infty)$, the lower estimate is $\mu([a,b])e^{-bs_-}(1-e^{-auR})$. Keep $u>0$ fixed through the large-period limit. The noise exponent $(3-\log8)\alpha/d$ exceeds $\alpha^2/d$. Sending $u\downarrow0$ last recovers $m(C)\ge 2\alpha^2/d$ even with a zero atom or singular spectrum. The same proof works after the inner mesh upper limit since the lag set is finite at fixed period.

The weighted bootstrap at lines 298–359 uses the preceding even grid point to get an upper bound on $T$ at short lags. At longer lags the vanishing factor on the circle gives $8^a e^{-L}$ multiplying the unknown supremum, which can be absorbed. The evenness of the weight at the two endpoints preserves the one-sided signs. At $a=11,L\ge256$ the rough constants used at lines 982–988 suffice.

An independent rational interpolation check used a common denominator and polynomial numerator interpolation. For the kernel $f(z)=1/(1-tz)$ it reproduces the exact remainder $B(z)B(t)/(1-tz)$ at both test points. The 302 differences include both parities and $L=12$. Replacing the alternating comparisons by a single direction fails at $R=192,d=1,n=48,u=1/3$. With $C(s)=0.99^s$, either $T=0$ or $T=1$ gives zero error for the corresponding fixed direction while $C(64)-C(128)>6e^{-6}$.

### A stronger sufficient rate from the full strip

For $0<\alpha\le1/4$ the original hypotheses in lines 102–122 suffice for

$$
m(C)\ \ge\ \frac{2}{d}\int_0^\alpha
\log\big(\sec(\pi t)+\tan(\pi t)\big)\,dt
\ >\ \frac{\pi\alpha^2}{d}.
$$

Use $W(z)=R/2+(2R/\pi)\arctan z$, mapping the unit disk onto $0<\Re s<R$. The transform $f=(T-C)\circ W$ is bounded by $M$. Boundary continuity at the two ends of this strip is unnecessary. Apply the residue argument on interior circles of radius tending to one. At every fixed finite $n$, the minimum modulus of the finite Blaschke product on those circles tends to one.

The radii are $r_j=\tan(\pi/4-j\delta)$ with $\delta=\pi d/(2R)$. The two evaluation points are $\pm v$, where $v=\tan(\pi u/4)\le2-\sqrt3<\sqrt2-1\le r_j$. The absolute inverse spacing factor is

$$
\frac{1-r_ir_j}{|r_i-r_j|}
=\frac{\sin((i+j)\delta)}{\sin(|i-j|\delta)}
\le\frac{i+j}{|i-j|}.
$$

The inequality follows from decreasing sinc on the relevant interval. Also $\sum_i(1-r_i)\ge\sum_i i\delta=\pi L/4$ by the derivative of tangent. Thus $B'/B\ge (\pi L/4)/(1+v)^2$ on $[-v,v]$, which eventually exceeds $1/(\sqrt2-1-v)$ since $L\to\infty$. This keeps the one-sided sign and the same $8^n$ bound. The residual is at most $2M B(v)/(1-v)$.

For fixed $v$, the exponential rate of $B(v)$ per unit period is the integral of $-\log((r(t)+v)/(1+vr(t)))$ over $[0,\alpha]$, divided by $d$, with $r(t)=\tan(\pi/4-\pi t/2)$. This follows by Riemann sums. At $v=0$ the integrand is $h(t)=\log(\sec(\pi t)+\tan(\pi t))$, its largest value at each $t$ as $v\downarrow0$. Since $h'=\pi\sec(\pi t)$, its mean on $[0,\alpha]$ is at most $\pi\sqrt2/8<3-\log8$. Hence noise does not limit the estimate. Apply the same interval lower bound and send $u\downarrow0$ last. The strict comparison follows from $h'(t)>\pi$ for positive $t$. The clover Ward conversion divides the improved rate by two.

The independent check takes $n=55,\tan\delta=1/147$. This makes all mapped radii rational and verifies 1,485 spacing inequalities as well as the log-derivative margin at $v=1/4$.

## Endpoint, positive transfers and matching

At lines 378–427 the moment coordinates are $B/A$ and $(A+D)/(2A)$. The closure matters at $A=B<D$. For positive defect the minimizing corner preserves order because $2t\le b-a$. Its quadratic terms in $t$ cancel exactly. The filter on a fold of period $2(n+1)d$ multiplies both contributions by $(1-e^{-dE})^2$ after shortening the period by $2d$. The ratio argument at lines 439–486 has the same upper moment support for both filtered measures. The defect becomes positive eventually, so the logarithmic limit is well defined. For unfiltered $C(j)=1/(j+1)$ I obtained $t_n/D_n=(n^2-n-1)/(4n^2-n-2)$. For $C(j)=1+4^{-j}$ the unfiltered defect is eventually negative and the filtered ratio equals $1/7$.

For lines 567–630, write the total strip width as $\ell=4-2b$. The two gaps are $2b+s$ and $2b+R_p-s$, both positive at either endpoint. Transposition of the absolute squared entries exchanges them. A negative difference of energies contributes a multiplier $e^{R_p|E|}$ at the positive energy, integrable by the far endpoint. A zero difference contributes twice its original weight. [Lüscher, section II B](https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf#page=7) proves strict positivity for his group convention. The general nonnegative statement here follows directly from the real Gram pairing, its tensor powers, commuting gauge projection and split spatial weights, as in `binary-stress.tex` lines 305–355.

I computed the unconditioned periodic law of a two-state spin chain with nonconstant transfer eigenvalue $2/3$, using all four marked sites. At mesh $1/9$, $P=12$, the unequal-time mark $1+2x+3y+5xy$ on the two indicated slots has unequal endpoint values. Adding the reflected partner gives the predicted fold at all 37 lags. An odd mark on either side of time 1 gives the normalized fold at all 73 lags with $R=P-4$. This tests the distinction between the physical circumference and the parameter in the folded kernel.

The [thermal spectral representation in Brandt et al., equations 2.4–2.5](https://arxiv.org/pdf/1212.4200#page=3) distinguishes a thermal spectral density from its reconstructed comparison. In lines 1161–1196 the finite example satisfies the KMS condition directly. For $\alpha_t(B)=e^{itH_0}B e^{-itH_0}$ and the Gibbs state $\omega_R$, the entire function $\omega_R(A\alpha_z(B))$ takes the value $\omega_R(\alpha_t(B)A)$ at $z=t+iR$ by cyclicity. It is bounded on the closed strip since the spectrum is finite. Taking $A=B=F$ at imaginary time gives the printed trace formula.

The signed flips anticommute, and distinct flips have zero diagonal trace in a product energy basis. I used $x_i=1/8,1/2,7/8$ and solved for strictly positive probabilities matching $1/(j+1)$ for $j=0,1,2$ at $R=576$. The resulting eight-dimensional transfer has a unique ground state. Its first vacuum lag differs from $1/2$, and its fourth thermal lag differs from $1/5$. This rules out identifying the matched data with the vacuum of that same finite transfer. The manuscript allows the transfer to vary.

The domination proposition at lines 754–816 needs the accumulation of translate times. Orthogonality in the sum measure gives a Laplace transform analytic around zero by Cauchy–Schwarz. Its vanishing implies density by Fourier uniqueness. On a finite mesh this conclusion can fail. For $p(E)=a+b2^{-E}$ one has $p(-1)=3p(0)-2p(1)$. Thus the quadratic form for $\delta_1+2^{-m}\delta_{-1}$ is bounded by $1+13\cdot2^{-m}$ times that for $\delta_0+\delta_1$ on these two translates, although the latter measure gives zero mass to the negative atom. This is consistent with the manuscript's restriction.

The exact-grid norm estimate uses the [shifted Legendre norm](https://dlmf.nist.gov/18.3#T1) and the [Jacobi bound](https://dlmf.nist.gov/18.14#E1). The continuous upper estimate uses the [Laguerre bound](https://dlmf.nist.gov/18.14#E8) and [finite expansion](https://dlmf.nist.gov/18.5#E12). After scaling by two the coefficient bound is $2^a I_a(f)/\Gamma(a)$. The mirror map has norm at most one third for the stated choices, giving correction norm at most one half by the reverse triangle inequality and extension. For the thin family the low-energy window at lines 1254–1264 has width $R^{\tau-1}$, whose log cost is lower order than $R^\tau$. The shifted upper estimate allows $p=1,D=8,c=2^{-14},b_p=1$, tested independently. The constants depend on the chosen density and weight. No locality or common transfer is inferred.

## Which phase and which field

The construction pin in `Independent/ConstructionRun.lean` lines 14–31 and `Nonperturbative/Continuum.lean` lines 28–48 chooses the family before refining. The schedule in `Lattice/Scale.lean` lines 28–55 gives strictly increasing integer periods. `Source/Insertion.lean` lines 77–114 and `Extraction/LatticeFamily.lean` lines 68–99 provide the real form, products and motion laws. The fixed-position and totality inputs are in `adjacent-energy.tex` lines 341–425 and 574–614. For each mark take the mesh limit first, then the volume subsequence for that mark. Positivity separates the two mark measures. Totality allows a spectral projection to be tested on that list. Even sample counts preserve the alternating signs under telescoping. The number of periods per count is bounded because they are distinct integers in an interval of fixed length.

The resolution is on *whole words* in `Phase/Mixture.lean` lines 78–91 and 113–149. Continuity and full support lift a nonnegative continuous test with zero mean to zero in every character. `EveryPhase/Extension.lean` lines 51–80 supplies the onto map and vacuum uniqueness at every character, with spectral projections in `Next/BOUNDARY/Core.lean` lines 198–215. For finiteness the extra common null-space argument of `adjacent-energy.tex` lines 1046–1115 uses the designated nonconstant trace in `Nonperturbative/HeadlineSpec.lean` lines 84–95.

The 44-link identity in `clover-section.tex` lines 138–180 has a factor of four which cancels in the normalized ratio. Its calibrated comparison covers any **fixed** list at separated points. The Ward estimate in `binary-stress.tex` lines 604–745 requires translation identities on a total family, conservation and the same stress. It gives $m(C_\chi)\le2m_\chi$. For the dyadic test use the common normalization $M_0$ and a fixed number of separated pair slabs first. Large gaps then give ground projections between entire pairs. Taking moments and finally roots recovers a maximum by full support. A specified character also needs its evaluation on the ground algebra.

For lines 882–931, `logarithmic-effects.tex` lines 141–167, 193–197 and 672–765 give the local assumptions and the numerical weighted charge bound. Its pointwise onset may depend on the theory. Here `EveryPhase/Pack.lean` lines 196–206 and `OS/Slabs.lean` lines 109–113 bound a one-point slab by $C v^{-A}$ uniformly in the character. With the same continued field this gives $\sigma_\chi([0,B])\le e^2 C^2 B^{2A}$ at $v=1/B$. Exterior multiplication by spatial momentum costs at most $E^2$ in squared norm. Rotations account for the factor three. These facts give the required uniform tail without requiring a phase-independent onset in the companion theorem.

At lines 948–1000 take $a=b/(24\log(1/b))^{1/\gamma}$ before choosing a phase with $m_\chi<a$. The part above $b$ is bounded by $b^{12}$ times the common tail bound, hence is $o(a^{10})$. Below $b=1/s$, the two differences and the pad dominate a fixed multiple of $E^2$. Thus the supremum of the filtered readings has the claimed lower bound. At a record the next value is at least three quarters of the current one, forcing successive records incompatible with the inverse-square upper bound. Separate minimizing folds are allowed for each character and scale. The contradiction requires the inequality at all sufficiently large scales.

### Discriminating control for the uniform tail

The converse can fail at the level of the explicit measure assumptions if one replaces uniform tail control by a finite tail in each phase. Take $d=1,\gamma=1/4$. Use the compact set of characters $0,1/j$ for integers $j\ge2$, with probabilities $2^{1-j}$ at $1/j$ and zero at 0. Set

$$
\lambda_0=\sum_{m\ge1}m^9\delta_m,
\qquad
\lambda_{1/j}=\lambda_0+j^{-2}e^{-j^2}\delta_{1/j}
+e^{j^{3/4}}\delta_{j^2},
\qquad
d\sigma=E^{-2}d\lambda,\quad d\nu=e^{-2E}d\sigma.
$$

Take each threshold to be its positive measure edge. Each measure has polynomial growth with its own constant. All positive-time heat readings are continuous in the character. The charge lower bound holds with a common constant. For $1/j<a\le1$ the high atom contributes at least one, and for $a\ge1$ the integers in $[a,2a]$ give at least $e^{-2^{1/4}}a^{10}/2$. The common tail fails because of the factor $\exp(j^{3/4}-\sqrt{j}/2)$.

Nevertheless $G_\chi(s)\le 2^{25}e^{-s^{2/3}}$ uniformly for $s\ge1$. The low atom costs $j^2+s/j\ge s^{2/3}$, all higher atoms decay at least as $e^{-s}$, and $M_0\ge e^{-2}$. The explicit prefactor follows from $m^7\le7!\binom{m+6}{7}$. Folding $G_\chi$ itself is admissible and gives error at most $2^{25}e^{-(R-n)^{2/3}}$, eventually below $e^{-3n}$ despite a zero infimum of thresholds. This scalar family violates the common slab estimate. It illustrates the need for the uniform assumption and makes no claim to realize a relativistic field theory.

## Reproduction

Run `python3 -B periodic_corrections_audit.py` from the problem directory. The independent standard-library checks passed for 302 interpolation differences, 1,485 full-strip node pairs, 37 paired and 73 odd spin-chain lags, a dimension-eight Gibbs trace at period 576, 15 endpoint cases, 81 dyadic control scales and 25 thin-spectrum scale and lag pairs. These are exact finite controls. The limiting arguments above are analytic.
