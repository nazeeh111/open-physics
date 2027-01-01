# Four-dimensional Yang–Mills theory

**Open problem.** The [Clay statement](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) asks for an admissible nontrivial theory for every compact simple gauge group and a finite, strictly positive lower energy edge above the vacuum. The [Clay register](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) still lists the problem as unsolved. This collection contains partial results. The unresolved part of each route below is an estimate in the physical infrared for the specified Yang–Mills system, together with any additional matching hypotheses of that route.

[Research index](research-index.md) · [Group statements](audit/group-recheck.md) · [Source audit](audit/sources.md) · [Verification record](audit/README.md) · [Lean coverage](lean/README.md) · [Contributions](audit/credits.md) · [Earlier investigation](earlier-investigation.md)

## Where the investigation stops

The [research summary](transfer/README.md) separates the mathematical results from the missing infrared estimate. One route compares the ordinary Wilson integral with the integral obtained by shifting the time boundary through half a spatial period. A [sufficiently small change on one physical cube](transfer/output/pdf/exchange.pdf) would control all but a bounded number of transfer levels, given a short-time trace bound. We do not know that the change is small enough. Section 4 shows why exchanging individual link pairs cannot give the required comparison.

[The missing estimate](transfer/CHALLENGES.md#one-shifted-boundary) · [Two finite observations](transfer/output/pdf/records.pdf) · [Boundary checks](transfer/checks/exchange.py) · [Review reports](transfer/review/README.md)

## Two squares at equal distance, opposite responses

Increase the inverse coupling at an elementary square in the 34 plane. How does the mean trace around a square in the 12 plane respond? In the ordinary weakly coupled Wilson model the answer depends on the direction. At the same distance $5k$ the response is negative along $(0,0,5k,0)$ and positive along $(3k,0,4k,0)$ for sufficiently large $k$ in the range of [Theorem 9.1](transfer/output/pdf/crossed.pdf#page=22).

The first Gaussian contribution is zero. The [interaction calculation](transfer/paper/crossed.tex) resolves the sign from the Wilson action. These lengths shrink in physical units. The result rules out one proposed monotonicity property and leaves the large-distance decay rate open.

[Check the angular constants](transfer/checks/tilt.py) · [Reproduce a finite box](transfer/checks/crossed.py) · [Read the formal scope](transfer/formal/README.md)

## Can one lattice test the continuum spectrum?

[A single lattice test for the physical spectrum of Wilson observables](transfer/output/pdf/words.pdf) fixes the observation scale before the observable is chosen. Under quantitative hypotheses on one matched Wilson construction, a common decay rate on that infinite lattice would give a physical lower bound in every supported phase. The [fixed lattice test](transfer/CHALLENGES.md#the-fixed-lattice-test) remains open for the interacting law.

[One Wilson step](transfer/output/pdf/pinning.pdf) shows how observing a grid suppresses long-range dependence among the remaining links. [Central defects](transfer/output/pdf/lifts.pdf) tracks what happens through refinement, and [components and the vacuum](transfer/output/pdf/components.pdf) treats the group action and physical spectrum. A gapless field can pass the conditional test and keep its slow mode on the observed grid.

A [resampling test](transfer/output/pdf/boxes.pdf) instead asks how long one momentum-density observation survives conditional updates of physical boxes. Its [fourth-power estimate](transfer/CHALLENGES.md#one-stress-observation) remains open on the continuum trajectory. A [separate lift through a finite normal subgroup](transfer/output/pdf/planes.pdf) transports given local field data using a modified action with extra link labels.

## How much can one time slice predict?

Start with [Yang–Mills spectra from Euclidean measurements](transfer/README.md). The [probability theorem](transfer/output/pdf/angles.pdf) computes the most two ordered lists can reveal about one another from conditional bounds on their pairs. In the Gaussian example every individual coefficient tends to zero while the correlation of a collective mode tends to one.

At fixed spatial lattice spacing, [the first physical band](transfer/output/pdf/band.pdf) has a volume-independent lower bound at strong coupling. On a different route toward the continuum, [two reflection cuts](transfer/output/pdf/collars.pdf) reduce the problem to estimates on retained fields. The [missing three-strip inequality](transfer/CHALLENGES.md) concerns the actual interacting Wilson law on the chosen trajectory.

[All new papers and research notes](transfer/ARTICLES.md) · [Lean 4](transfer/formal/README.md) · [Run a check](transfer/REPLAY.md) · [Source assessment](transfer/sources/AUDIT.md) · [Contributions](transfer/CREDITS.md)

## Stress criterion of 20 December 2026

**[One stress three-point function and the full vacuum threshold](paper/one-triple.pdf)** · [LaTeX](paper/one-triple.tex) · [Source archive](paper/arxiv/one-triple.tar.gz) · [Independent review and replay](audit/reviews/one-triple-disposition.md)

Take three copies of the momentum density $T_{01}$ and two fixed spatial momentum windows with disjoint directions. Let $K_g,K_h>0$ be their lower radii, in energy units. Theorem 1.1 gives a **conditional equivalence**. Under the stated field and phase hypotheses, the exponential rate $\Lambda$ of the signed three-point signal satisfies

$$
 \inf_{\chi} m_\chi>0 \quad\Longleftrightarrow\quad \Lambda>K_g+K_h.
$$

The same theorem applies to one chosen phase using its own correlations. The periodic Wilson measurements in Section 6 give the average over the supported phases. The average is taken **before** the absolute square. The proof uses translation charges on a total family of words to exclude the entire interval of low positive energies. It allows continuous spectrum at zero and a phase with no individual probability. A single arbitrary correlator would not justify this step.

**What remains open.** Prove the strict excess on the matched Wilson family. Equivalently, the unfiltered prescription in (6.5) needs a positive exponential rate. It uses just a reference pair and an ordinary triple of the 44-link event at each integer, with a prescribed schedule of offsets. First remove the mesh at each fixed period and each fixed reading. Then take the specified large-volume limit. Take the large-time rate last. A finite-volume fit or an estimate just at the cone rate does not prove either strict inequality. No claim is made that the interacting estimate holds for any group.

[The earlier work](research-index.md) and its original verification scope are preserved. The construction inputs, the proof for one specified representation and the new measurement are distinguished in the [status record](audit/paused.md).

## Citing the energy-density comparison

The [review and citation record](ward-gap-review.md) concerns the pinned version of [From the energy density to the full vacuum gap](https://github.com/nazeeh111/open-physics/blob/bc8674e06329415e7b04e124ef47a57aa0d20e52/problems/yang-mills-existence-mass-gap/paper/ward-gap.pdf). Under its hypotheses the energy-density edge lies between the full vacuum threshold and twice that threshold. A closely related comparison was posted by Liuning Peng on 12 December 2026 by a different, real-time route ([note](https://gist.github.com/Magicalliuning/f82c6c8e697f44584fb7d79e40320b01)); no priority is claimed. The [BibTeX entry](ward-gap-review.md#cite) records the historical review copy at 7b1196e. The linked correction at bc8674e removes the unchecked Wilson application from the abstract and qualifies its discussion in the text. The scope of later computational and agent checks is recorded separately in the [verification record](audit/README.md). The articles are unrefereed.

## Which theory and which spectrum?

Use [one construction witness](audit/sources.md) throughout. The assessed October construction is an external input. The [November acceptance and matching statements](audit/group-recheck.md) identify their respective witnesses. Its formal target retains an extraction and a designated character of a vacuum decomposition. A periodic correlation can converge to the average of many phases. Statements about the selected character require a separate argument. None of the local Lean results verifies the upstream construction or the complete application of these estimates to it.

Fix the group and the chosen phase $\chi$. Use physical units with $\hbar=c=1$. Write $H=H_\chi$, $\Omega=\Omega_\chi$ and $m=\inf\operatorname{spec}(H|_{\Omega^\perp})$. The translation Hamiltonian must have a simple vacuum in the setting used here. A nonconstant centered trace correlation of this same phase gives a nonzero vector in the vacuum complement. The spectral projections for $[1/j,j]$ exhaust that complement, so some nonzero excitation has bounded positive energy. This proves finiteness given those inputs. There can still be positive spectrum arbitrarily close to zero.

For the stress tensor generating translations let $M_2$ be the infimum of the positive invariant masses in its timelike spin-two vacuum measure. The [local Ward and reconstruction argument](paper/spin-two.pdf) gives

$$0\le m\le M_2\le 2m<\infty.$$

It uses the charge on a total family of word vectors. A measurement of one arbitrary correlator does not supply this comparison. A closely related bound appears in Liuning Peng's public note of 12 December 2026 ([spin-two comparison](https://gist.github.com/Magicalliuning/ca0892771c57d149035c48c5167474ea)). Its proof has not been independently reviewed here.

## A gap test on one spacelike patch

A vacuum two-point function has no spectral weight on a spacelike patch in **either** a massive or a gapless relativistic theory. Instead consider a transition of the momentum density $J=T_{01}$ between two excited states. Let $k=(\tau,\mathbf k)$ be the difference of their four-momenta, with $|\mathbf k|>\tau>0$. The forward cone gives the input energy bound

$$
 d(k)=\frac{|\mathbf k|-\tau}{2}.
$$

Under the point energy and translation charge hypotheses in [Null pairs in the transfer support of the stress tensor](paper/null-pairs.pdf), **a gapless theory attains this minimum in closed block support at every such difference**. This means nonzero blocks between every pair of neighborhoods of the specified momenta. It requires no eigenstates on the light cone. The proof enlarges an excluded region by the double-cone theorem, continues in the squared spacelike length and applies the charge identity twice. The second application uses a total physical family.

For a fixed smooth filter $f$ supported on one bounded patch strictly inside $|\mathbf k|>\tau>0$, let $W_p(f)$ be the normalized squared filter reading in [Section 6](paper/null-pairs.pdf#page=12) at physical period $P_p$ **after** removing the mesh. The missing Wilson estimate on this route is

$$
 \limsup_{p\to\infty}\frac{-\log W_p(f)}{P_p}
 \ >\ \inf_{f(k)>0}d(k).
$$

The right side is already positive. Equality leaves the test inconclusive. A strict inequality with the stated periodic and physical attachments would give a common positive gap in the same tested characters. We have no such inequality for the calibrated Yang–Mills family.

The [unbounded-frequency argument](paper/spacelike-transfer.pdf) recovers the full threshold at one fixed length. Separate [bounded-frequency](paper/bounded-transfers.pdf) and [two-scale](paper/fixed-frequency.pdf) arguments approach the light cone. [Euclidean time samples](paper/thermal-samples.pdf) give a finite prescription at each resolution and period. [Four scalar sites](paper/scalar-transfers.pdf) exhibit a nontrivial thermal signal and show how sending the period to infinity first can give a different rate.

## Which phase can carry arbitrarily small energies?

The [ordered-field argument](paper/ordered-fields.pdf) compares heat-regularized products to word vectors using the attachment of the specified October run. The estimates on bounded energy intervals and the local translation and rotation laws concern those same physical fields. They use the cited construction and the analytic inputs listed in the paper. The change of designated character in Proposition 1.3 uses the trace tests quantified over final records of that family. We have not compiled that change as a new upstream Lean theorem.

With the common quantitative charge bounds, if one supported phase has a gap then all sufficiently nearby characters have a common positive lower bound. Thus, if the infimum over the compact character space is zero, **one supported character has threshold zero**. That character can have probability zero. The article gives distinct tests for some, almost every and all supported phases. For the ordinary pair ratio $Z(u)$ at time $u$ relative to $t$, Section 7 proves $Z(u)\le(t/u)^6$ for $u\ge t$. This upper bound still permits gaplessness.

## Why an extra power of the mesh fails

Let $W_p(g)$ be the fixed-period continuum limit of the normalized filtered measurement below for $0<E_{\rm out}-E_{\rm in}<g$. For a physical period $P_p$ define

$$
 \alpha(g)=\limsup_{p\to\infty}\frac{-\log W_p(g)}{P_p}.
$$

The [thermal transition theorem](paper/thermal-edges.pdf) gives $0\le\alpha(g)\le m_\chi$ for every character with the stated matching and charge hypotheses. It uses a uniform bound on a growing column of reflected insertions and the translation law on a total family. If the vacuum pair has no weight in this interval, the infimum of the **input** energies of these transitions is exactly $m_\chi$. This includes continuous spectra.

In particular $W_p(g)>0$ at every sufficiently large fixed period on these hypotheses. The extra mesh power suggested in [Clover correlations, Corollary 6.1](paper/clover-section.pdf) is therefore impossible for this system. The normalized ratio can still go to zero as $p$ increases. A positive rate even on a subsequence would give a quantitative lower bound on $m_\chi$. Neither vanishing for a positive $g$ nor a positive rate is proved.

A [second comparison](paper/periodic-corrections.pdf) uses the symmetry about half the period. If the specified alternating one-sided errors are $O(e^{-3n})$ on $n$ lags of physical step $d$, with $nd/R\to\alpha\in(0,1/4]$ for the available interval $R$, Proposition 2.2 gives a threshold strictly above $\pi\alpha^2/d$. A full-space application requires the same physical parameters on the total list in Theorem 5.2 or the separate stress comparison. Positive finite examples show that accurate agreement on one bounded interval is insufficient.

## Can three neighboring times decide the gap?

On the specified construction, [three readings at each cutoff](paper/adjacent-energy.pdf) determine the threshold in the limit. The event changes with the cutoff. It cycles through a countable family of calibrated local word sums. Its two copies stay a fixed positive physical distance apart. Their extra displacements are $0,h,2h$, where $h$ is the mesh. For each fixed word sum first remove the mesh at fixed physical period along its recurring rows, then take the chosen volume refinement. The scaled differences of disagreement probabilities give

$$
 q_{1,f}(\xi)=\langle f_\xi,H_\xi f_\xi\rangle,\qquad
 q_{2,f}(\xi)=\|H_\xi f_\xi\|^2
$$

after selecting the phase $\xi$. The unweighted readings initially give averages. Section 5 explains how to recover a designated character using the ground projection and identifying data. It gives no effective rate. The vectors form a graph core, so exclusion of **all** spectrum in $(0,g)$ is equivalent to $q_{2,f}(\xi)\ge g q_{1,f}(\xi)$ for every trial. Here $g$ is a fixed positive physical energy, allowed to depend on the group.

Two results in Section 7 narrow the question further. Under the stated common null-space, trace and reconstruction inputs, there are one trial $w$, one interval $[a,b]\subset(0,\infty)$ and a single $c>0$ such that $\|\mathbf1_{[a,b]}(H_\xi)w_\xi\|^2\ge c$ in every supported phase. This establishes finite positive-energy excitations. It leaves the spectrum below $a$ open. Separating angular momenta gives

$$
 \max_\xi m_\xi
 =\inf_{f\ \mathrm{with}\ \min_\xi q_{1,f}(\xi)>0}
          \max_\xi\frac{q_{2,f}(\xi)}{q_{1,f}(\xi)}.
$$

Thus failure at **every** phase for a proposed $g$ has a single trial witnessing it with a uniform strict margin. The phase with the largest threshold need not be the one for which the other requirements of the Clay problem have been verified.

A different [boundary test](paper/binary-windows.pdf) uses one small box at positive time. At fixed physical step $d$, write $x=p_1-p_0$, $y=p_2-p_1$ for the successive increments of disagreement. The finite bound $y\le x-2x^2$ allows $y/x$ arbitrarily near one for small positive $x$. The missing estimate would bound $y$ by $e^{-gd}x$ up to a vanishing error uniformly over the stated events.

## What does a fixed event on 44 links measure?

The [momentum-density test](paper/binary-stress.pdf) and [clover comparison](paper/clover-section.pdf) give an event independent of the coupling on the specified Wilson family. The number of time shifts grows while their total extra physical length tends to zero. Corollary 6.1 of the comparison defines the nonnegative filtered sum $Q_{p,N}(g)$ and the reflected normalization $B(0)$. The needed estimate for this route is

$$
 \lim_{p\to\infty}\lim_{N\to\infty}Q_{p,N}(g)/B(0)=0
 \quad\text{for some }g>0 .
$$

Here $p$ indexes the chosen volume refinement and $N$ the mesh. Finite periods contain signed differences of transfer energies. The result concerns the physical vacuum spectrum only after both limits. With the stated conservation and translation identities on a total family, the estimate would give $m_\xi\ge g/2$ in all supported phases. The comparison at fixed separation bounds absolute errors and supplies no such vanishing.

The [spatial moments](paper/spatial-moments.pdf) use rotations and spatial differences of this same event. For the dimensionless curl moments $H_k$ at physical time $t+kd$, the common stress assumptions give a uniform bound on $\sum k^{3/2}H_k$. In a gapless phase satisfying the additional real-time charge assumptions, $\sum_{k\le K}k^{5/2}H_k$ grows at least logarithmically. The extra power of $k$ matters. Strict improvement over the light cone in Yang–Mills theory remains open.

## How much weight can remain near the light cone?

The [local entropy estimate](paper/logarithmic-effects.pdf) bounds relative entropy on a double cone of radius $R$ by a constant times $R$ times global mean energy. It assumes a translation-covariant local net with forward spectrum and a globally cyclic vacuum spanning the spatially invariant subspace. Applying the result to a stress tensor requires the paper’s additional field, locality, shell and translation hypotheses. Under those assumptions, for some numerical $\gamma>0$ and a fixed reference length $\ell>0$, a gapless theory has

$$
 e^{tp} C_{00}(t,\mathbf p)\ \ge\ \frac{c p^4}{t\,(\log(t/\ell))^{4/\gamma}}
$$

at sufficiently large physical times, uniformly on any compact band of momenta with $p=|\mathbf p|>0$. Here $C_{00}$ is the spatial Fourier transform of the centered energy-density correlation in the paper’s normalization. Proving a smaller order along a sequence at one such momentum would suffice on these hypotheses. Neither the required Wilson estimate nor all the additional operator hypotheses are established here.

## What can an endpoint observation detect?

In a [reversible continuous-time example](paper/winding-predictions.pdf) with transfer gap one, a bounded one-slice observation has an exponentially decaying correlation. The optimized polynomial of alternating conditional projections still has zero exponential decay rate for its squared cost. Winding currents in rare cycles cause the obstruction. In the same model the extra prediction variance from two more observations at the interval ends decays like $e^{-2kd}$ at physical lag $kd$. For the Wilson law this second estimate is a conditional test. It needs a common rate on the required approximations, together with the pressure and phase comparisons.

The [shrinking-probe comparison](paper/shrinking-probes.pdf) works on the specified October family. For each fixed calibrated word it constructs products of bounded measurements whose second time differences recover that word’s positive-energy threshold in the unweighted reconstruction. One choice uses a physical radius $O(k^{-2}\log k)$ around each insertion. The fine mesh is removed at each fixed period before volume tends to infinity, with the lag index $k$ fixed during both limits. The large-$k$ root can equal one, corresponding to threshold zero. A single word need not see the whole spectrum.

## A correlation test on three consecutive time intervals

In the [three-slab criterion](paper/rotating-bridges.pdf) observe the full spatial slices at times $0,d,2d,3d$ in the ordinary periodic Wilson law. Condition on the two outer slices. For the two inner slices take the supremum, over real functions bounded by one, of the positive part of

$$
 |\operatorname{Cov}(f,g)|-c\,\sigma_f\sigma_g .
$$

The covariance and standard deviations are conditional. The functions can depend on both outer values. Write $\Delta_{P,h}(c,d)$ for the average of this supremum over those values at period $P$ and mesh $h$.

**The missing Wilson estimate** at one fixed physical $d$ is

$$
 \liminf_{P\to\infty}\limsup_{h\downarrow0}\Delta_{P,h}(c,d)=0
 \qquad\text{for some }0<c<1/2 .
$$

No rate in $P$ is needed. With the short pressure bound and the physical identification of Section 7 on that same extraction, the threshold would satisfy

$$
 \frac{\operatorname{arcosh}(1/(2c))}{d}\le m_\chi<\infty .
$$

The proof uses a spatial sum of temporal differences and moves just one of the copies. A polynomial in alternating conditional projections controls the derivative. Its weighted moments omit invariant components. The [second test in Section 6](paper/rotating-bridges.pdf#page=15) uses only a specified family of measurements. Section 8 shows why rare endpoints in many independent copies can defeat a test with unrestricted functions even when the transfer gap is positive.

The [four retained slabs](paper/retained-bridges.pdf) version uses conditional information estimates at finite volume. Each observed outcome requires $O_\epsilon(P^3(\log P)^{9+\epsilon})$ bits, independently of the finest mesh at fixed period. This counts bits for one outcome. The full probability table can be exponentially larger. Neither test has yet been established on the calibrated four-dimensional trajectory.

## What the perimeter term measures

For the four-dimensional isotropic periodic Wilson law, [The perimeter coefficient and heat kernels for four-dimensional Wilson loops](paper/perimeter-limit.pdf) uses a fixed faithful action and the metric induced by its normalized real trace. For each fixed irreducible representation with Casimir $\kappa$, let $g$ be the diagonal of the inverse graph Laplacian on $\mathbb Z^3$. For every fixed $0<\epsilon<1/4$ and lattice lengths $\beta\le l,h\le\beta^{5/4-\epsilon}$, the estimate is

$$
 \mathbb E\chi(H_{l,h})=\exp[-\kappa g(l+h)/\beta]\,(1+o(1)).
$$

The character is normalized. The log estimate also gives an upper bound $\beta^{-5/2+o(1)}$ for the area coefficient in lattice units in infinite-volume limits of the periodic cubes. The estimates for a static pair take the volume limit at fixed coupling before the long-time limit. On grids, the Brownian parameter measures a change of conditioning radius. All distances in the relative estimate shrink in physical units under logarithmic tuning. The upper bound divided by the spacing squared gives no finite physical bound.

## Null translations and the vacuum threshold

[Null translations of the energy density and a Euclidean criterion for a vacuum gap](paper/null-primitive.pdf) tests whether a specified energy-density vector is in the range of $H-P_1$. Under its local translation law, stress and energy bounds, the test is equivalent to a positive vacuum gap. The hypothesis concerns translations on a total family of states. It gives a reason that this particular measurement can detect the full spectrum.

A finite Euclidean quotient $A_n$ uses $O(n)$ point locations in a fixed physical rectangle. If the theory is gapless, $\liminf A_n/\log n>0$. An upper estimate $A_n=o(\log n)$ on any unbounded sequence would suffice. It has to hold for the selected Wilson limit with the regulator and phase limits taken at each fixed test. This upper estimate remains open.

## Spatial and null tests of the vacuum spectrum

[Spatial measurements of the spin-two stress spectrum](paper/radial-stress.pdf) use a contraction $S(r)$ of the stress two-point function that removes the constant, scalar and null terms. With the local translation charges of that paper, gaplessness forces a positive lower limit for the maximum of $r^8 S(r)$ over a prescribed set of at most $\log_5\log\log(R/\ell)+O(1)$ radii in $[\sqrt{\ell R},R]$. The two Euclidean time planes can be kept a fixed distance apart. The matching of these stress entries to the selected Wilson phase at each separation is essential.

[Compact null averages](paper/null-averages.pdf) give a different test. In units of a fixed short length the best variance $V(T)$ over disk profiles with a fixed transverse sampling function satisfies

$$
\lim_{T\to\infty}\frac{-\log V(T)}{2\sqrt{2T}}=M .
$$

Here $M$ is the invariant mass edge detected by the energy density. Under the additional local field and charge hypotheses $M>0$ is equivalent to a positive vacuum threshold. The signed and positive tests have the same leading coefficient for regularly varying cumulative mass at zero. No value of $M$ for Yang–Mills is inferred from the optimization alone.

## What survives removal of the finer mesh?

For the [Wilson ball calculation](paper/ball-information.pdf) take two four-dimensional balls of radii $r,s$ and separation $R$ in lattice steps. In its weak coupling window the classical mutual information of **all links**, in nats, is

$$
  I=\left(\frac{21}{2}+o(1)\right)(rs/R^2)^8.
$$

For a ball and the exterior of a concentric larger ball the corresponding factor is $(r/R)^8$. The 21 quadratic coordinates left by gauge averaging are necessary to approximate the leading signed correlation. The proof for the Wilson measure is uniform in sufficiently large periods. The history and phase versions require the specified quantitative comparisons of the blocked laws. At a fixed retained spacing $a_i$ take the finer limit first, then the volume and phase limits as specified there. The bounds include all the indicated finer observations together and their local tails. The sharp asymptotics then take $i$ to infinity.

In the associated reflection space write $Y=a_i R H_i$ and $\theta=r/R$. For bounded unit tests on a ball, the spectral projections of centered vectors on a fixed nondegenerate bounded $Y$ interval in $[0,\infty)$ have norms at most $C\theta^4$. They lie within $C\theta^{9/2}$ of a space of dimension 21, with a matching positive lower bound at order $\theta^4$ in 21 directions. On $[0,\delta_i]$ with $\delta_i\downarrow0$ the bound improves to $o(\theta^4)$. Since $a_iR\to0$, even a fixed bounded physical energy interval shrinks in this variable. These results allow a small positive weight arbitrarily close to zero. Matching the tests to the physical field domain also requires justification.

The [growing spatial cubes](paper/quantum-cubes.pdf) estimate controls a different norm. It compares a low-energy reduced quantum state, including a reference system, with a product of vacuum marginals. The sharp positive energy interval there is of order $1/R$ **per lattice step**. See also the [fixed-patch channel and its entropies](paper/center-quantum.pdf), [optimal link truncations](paper/center-cutoff.pdf) and [two-plaquette limit at larger separations](paper/fourth-window.pdf).

## How long can the 21 directions be followed?

[Conditional curvature and separated Wilson observations](paper/conditional-flux.pdf) extends the two information formulas to many successive changes of grid, under the quantitative hypotheses of its Section 2. Put $H=\exp((\log\log b)^2)$, where $b$ is the retained inverse coupling scale. For equal radii $r$ between a sufficiently high power of $\log b$ and a sufficiently small power of $H$, take $b^\lambda\le R\le\exp(H^c)$ for fixed $\lambda>0$ and sufficiently small fixed $c>0$. The upper endpoint eventually exceeds every fixed power of $b$.

For $\theta=r/R$ the two-ball connected law admits a rank-21 approximation in variation with error at most $\theta^{10-o(1)}$. In a selected reflection space project the centered bounded unit tests onto a fixed bounded interval of positive length in $Y=a_i R H_i$, where $H_i$ denotes the energy operator. For every fixed dimension from 21 through 41 the best uniform error has logarithmic exponent **five** in $\theta$. Translates of the probes prove the lower bound. The argument includes local resolution tails.

The key estimates are on the actual random exterior, with a quantified exceptional probability. A fixed physical separation would require $\log R$ of order $b$. The argument reaches $\log R\le H^c=b^{o(1)}$. At the longer distance the discarded probability can exceed the whole signal. Proving an effective bound for repeated exceptional configurations and obtaining large-distance decay on the physical field family remain separate problems.

## Which of these observations are physical?

[Physical fields and Wilson observations in a selected phase](paper/physical-axes.pdf) uses an enlarged chamber estimate for one insertion, the common reconstruction at coincident spatial coordinates and the fixed-shape Maxwell comparison. Under its hypotheses, the 21-dimensional space of projected physical fields of degree four attains the sharp fifth-power error on the specified short-distance windows. It uses one set of observation functions for all selections, including supported characters of zero individual weight.

The paper also estimates the physical joint measure in scaled variables $u=tE$, $y=t\mathbf p$ as $t$ tends to zero. In the common normalization, the limiting density has rank 17 at each timelike point and rank three at the boundary from inside. Integration over an open timelike region gives rank 21. For fixed $0<a<a'$ and $\epsilon$ tending to zero sufficiently slowly, the leading trace in $a\le u\le a'$ and $0\le u-|y|\le\epsilon$ is $((a')^7-a^7)\epsilon/560$.

This measures high energies. In the outer half of this thin strip the invariant masses have order $\sqrt{\epsilon}/t$, which diverges in the resolved regime. Section 10 gives an explicit spectral comparison in which deleting any fixed interval of small invariant masses preserves the precision of the high-energy estimate. The missing strict bound at fixed physical momentum therefore remains essential.

## From shrinking measurements to one physical annulus

[Wilson observations at fixed physical separation](paper/physical-shells.pdf) extend the comparison of 21 directions to a fixed positive time difference. It assumes a common history of the retained fields and estimates on intermediate actions and exceptional sets. Identification with the physical fields needs the mixed, separated Gram limits and selection hypotheses of Section 12. The proof first selects with positive probability, removes the resolution error, and only then passes to a character which may have probability zero.

[Boundary profiles](paper/shell-profiles.pdf) give a test on one sufficiently fine fixed grid. Let $c_b(u)$ be the $b$th eigenvalue of the calibrated positive matrix in Section 1.3 of that paper. Under the stated comparison and charge hypotheses, for any $\beta>8$ the upper limit over dyadic $u$ of

$$
\frac{c_b(2u)}{c_b(u)+u^{-\beta}}
$$

is zero in a gapped phase and at least $2^{-8}$ in a gapless phase. The single energy-density direction allows $b=1$. The nine-direction comparison needs the full specified stress multiplet. The gapped direction needs the entire tested space to lie in the physical vacuum complement.

[One- and two-link changes](paper/annular-forms.pdf) give a sufficient test using the unmarked link marginal on $T/4\le |x|_\infty\le3T/2$ in the selected law. With the square-root conditional information exponent, gaplessness forces at least $c(\log T)^3$ independent directions with response at most $C(\log T)^6/T^2$ in the variational form of Section 1. It also forces that many positive modes of the rate-one conditional update generator below $C'(\log T)^{14}/T^2$. These are necessary consequences of a gapless physical spectrum under the hypotheses. The generator acts on the link distribution. Its rates are not physical energies. An upper bound excluding the required directions is missing.

## What can an approximation of two distant regions detect?

[Translation ranks and boundary observables in a selected vacuum](paper/boundary-ranks.pdf) gives the exact correction to the exponential rate for a spatial translation kernel on a bounded cube. In fixed physical units, at rank $k(\log t/t)^3\to s$ the rate of the best uniform error is $m_u+2(6s)^{1/3}$, where $m_u$ is the lower energy edge of the vector used. The paper constructs a vector of full spectral support under explicit hypotheses on one selected history. It also gives a test using one sampled position and a random sign at each end, on one level with $O(t^4)$ links per region.

The rank correction occurs even when $m=0$. To infer a positive gap from the joint law in Theorem 6.2 at fixed spatial size, a rate strictly greater than $2(6s)^{1/3}$ is needed. This strict estimate is still open. The level used in the test is a retained level after cutoff removal, infinite volume and phase selection.

## What survives changes to thermal data?

[Random Fourier probes and the ranks of thermal transition kernels](paper/transition-ranks.pdf) allows arbitrary changes to normalized columns of transition amplitudes within a fixed total squared-norm budget $\rho$ between zero and one. After the change it applies one independent unit complex phase per momentum. At fixed spatial size, if $k(\log t/t)^3\to s$, the optimized median error has exponential rate between the lower and upper $\rho$-quantiles of the limiting energy law plus $2(6s)^{1/3}$. These bounds agree unless the distribution function has a plateau at that height. A modification chosen after seeing the phases can defeat the test at vanishing cost.

The Wilson comparison keeps signed thermal differences $\Delta$ and uses $\Delta-|\mathbf p|$ on a fixed physical band. Under the assumptions of Section 7, optimizing over local word sums and taking the preparation limit in the stated order gives the selected rate $\sqrt{b^2+m_\chi^2}-b+2(6s)^{1/3}$, where $b$ is the largest momentum radius in the support. Without selection one obtains the common threshold. The strict improvement above the rank correction is unproved.

## Independent tests of the physical threshold

* The [temporal energy-density response](paper/one-column.pdf) at a single spatial point uses the translation law on a dense family. Under its hypotheses a strictly positive threshold is equivalent to a cubic expansion with remainder $o(\lambda^{7/2})$ in squared lattice frequency $\lambda$ at zero. In a gapless phase even continuous positive spectrum approaching zero forces a fourth derivative of order at least $\lambda^{-1/2}$. Comparisons away from zero leave that small-frequency upper estimate open.
* [Spatial heat](paper/physical-heat.pdf) tests products of bounded measurements at prescribed total momentum. A strict loss for arbitrarily many factors could exclude a vanishing threshold, subject to detection and the stated heat comparison. [Diagonal columns](paper/diagonal-columns.pdf) instead test how the response is distributed over initial states and what count it forces at zero spatial momentum.
* [Momentum aliases](paper/lattice-aliases.pdf) gives recovery up to an explicit fraction of the energy cutoff from a folded cone and positive transfers in every coordinate. A Gaussian example limits this conclusion. Recovery of true momentum by itself gives no strict improvement above the cone.

## A test at one prescribed momentum

Assume the separated-correlation and phase hypotheses in [Local Euclidean words at a prescribed momentum](paper/local-fiber.pdf). Choose a nonzero physical momentum $p$ off the coordinate planes, a fixed physical time $t>0$ and any open test region in positive time. For a finite linear combination $F$ of the permitted words let $A_h$ be its Fourier sum over the spatial lattice, with factor $L^{3/2}/N^3$ at one exact momentum tending to $p$. Here $h$ is the mesh, $L$ the physical period and $N=L/h$. Write $R_h(F,u)$ for the reflected pairing at extra time separation $u$. Even at $u=0$ the two fields have positive time margins.

A sufficient estimate in the unselected periodic law is that **one** $g>|p|$ works for **every** such $F$ in

$$
\limsup \left(R_h(F,t)-e^{-g t}R_h(F,0)\right)\le 0 .
$$

Use the same calibrated extraction for each fixed test. This condition gives $m_\chi\ge\sqrt{g^2-|p|^2}$ for every supported phase under those hypotheses. For a single phase use its corresponding ratios in [Theorem 1.3](paper/local-fiber.pdf), with the limits of the approximating words taken after the regulators. The variational supremum is $e^{-t\sqrt{|p|^2+m_\chi^2}}$. One arbitrarily chosen word or one finite matrix cannot replace the full family. The sign at $g>|p|$ remains unproved in Yang–Mills theory.

An alternative uses [positive energy differences at fixed total momentum](paper/transition-threshold.pdf). It measures transitions in the periodic state. It removes static contributions, then resolves phases using distant measurements. The [stationary comparison](paper/stationary-band.pdf) uses a different hypothesis, namely convergence of separated measurements after infinite time at fixed spatial regulator. A [compact spin example](paper/compact-transfer.pdf) has a positive limiting first transfer energy and a massless periodic limit. It illustrates the importance of matching the measured sector.

## What a low vacuum threshold forces in a periodic box

[Counting Wilson transfer levels in windows of fixed energy width](paper/sector-entropy.pdf) gives a conditional lower bound at total energy $eV$, where $e$ is energy per spatial volume and $V$ is the physical spatial volume. Under its thermal, phase, momentum and local operation assumptions the logarithmic count per volume at one exact lattice momentum has lower coefficient at least $1/m$ on the scale $e\log(e_{\rm ref}/e)$. The maximizing momentum may vary with the cutoff. The width in energy units is chosen before the mesh and volume limits. A positive derivative of the preparation energy is used to reach this fixed width.

At zero total momentum two copies have the same lower coefficient per combined volume. For **one copy** the estimate at zero momentum counts all levels below $eV$ and gives a lower coefficient $1/(2m)$. It allows a supported phase of zero individual probability. A finite upper bound on this latter coefficient along any sequence of energy densities decreasing to zero would exclude $m=0$ under the same dense matching assumptions. That upper bound is open.

## What a rare local excitation costs

Suppose a selected vacuum has a local contraction with spectral weight at least $\exp(-A)$ at energies in $[s/2,s)$. Under the matching, reflection and thermal assumptions of [Rare local transitions](paper/rare-cells.pdf), one can repeat this preparation on cells of side proportional to $D(A)/s$ and detect exponentially many states. [Time averages and square roots](paper/weighted-cells.pdf) reduce $D(A)$ from $A^2\log(2+A)$ to $A\log(2+A)$. If $A=O(\log(1/s))$ in fixed units, the latter result forces a lower bound of order $t^{-3}/(\log t\log\log t)^3$ on the logarithmic thermal trace per spatial volume. There is a separate comparison at exactly zero momentum under the stated translation hypotheses.

A bound on the spin-two mass measure near zero as in Section 8 of the first paper allows bounded $A$ in the gapless case, giving a lower bound of order $t^{-3}$. In both arguments the cell and spectral window are fixed before cutoff removal at fixed volume. Large volume comes next. The missing infrared upper estimate must apply to the same systems as the preparation.

## Counts at zero spatial momentum

For a distinct sufficient test, let $Z_L(u)$ be the heat trace above the ground energy on the spatial torus of side $L$. Assume the [periodic matching conditions](paper/periodic-rank.pdf) and $Z_L(L+t)/Z_L(L)\to1$ for one fixed $t>0$ at the same bare couplings. Under the detection hypotheses of [Pairs of Fourier modes](paper/paired-momenta.pdf), a count $o(L^3)$ at exactly zero momentum below a fixed physical energy $g>0$ gives $m\ge g/2$. No such count is proved for the calibrated Wilson cubes. [The invariant sector of a graph Hamiltonian](paper/neutral-layers.pdf) illustrates why a cost for all local charges alone does not control this count. That example has additional loop interactions.

The [thermal population comparison](paper/calibrated-rank.pdf) and [multiplicity estimates](paper/center-frame.pdf) give other hypotheses linking absolute levels to the initial states carrying the measurements. Passing from finite time to a stationary state, removing the cutoff and taking infinite volume all require the specific limit order in the chosen theorem.

## A two-point infrared test

The [curl theorem](paper/curl-weight.pdf) adds local **geometric rotations** on a total domain, compatible point fields with polynomial energy bounds, and the local operator assumptions in its Section 2. The [rotation example](paper/rotation-defect.pdf) explains why one must check the rotation hypothesis separately. Let $\sigma$ be squared invariant mass and normalize the timelike spin-two measure $\rho_2$ by the orthogonal rest-frame projector of that paper. Under these hypotheses, if $m=0$, for every $B>0$ one has

$$
\liminf_{u\downarrow0}\frac{1}{\log(B^2/u)}
    \int_{[u,B^2]}\sigma^{-3}\,d\rho_2(\sigma)
\ \ge\ 3465\pi^2\gamma>0 .
$$

Here $\gamma$ is the numerical constant of the paper. This covers continuous accumulation with no isolated massless particle. It requires no gap in the trace channel. The proof combines a compact angular charge, [compression estimates](paper/local-energy.pdf) and [local detection](paper/detector.pdf). The [weighted comparison](paper/sector-cap.pdf) strengthens the pointwise consequence for the vacuum curl norm.

A corresponding **missing estimate** uses separated, compactly smeared Euclidean data of the chosen phase. Put $D_{ij}=\partial_i T_{0j}-\partial_j T_{0i}$. For each $t>0$ use the real probability profile $t^{-4} f((u-t/2)/t)g(\mathbf x/t)$ from the final corollary of the curl paper. Let $G(t)$ be the sum of the three squared reflection norms. For any $t_0>0$ it would suffice to prove

$$
\liminf_{R\to\infty}\frac{1}{\log(R/t_0)}
   \int_{t_0}^R t^{10}G(t)\,\frac{dt}{t}
   < \gamma\,\frac{e^{-10}(8^{12}-6^{12})}{48}.
$$

Both sides are dimensionless. Every fixed separation is formed in the chosen limiting theory before the large-distance average. The earlier [flatness alternative](paper/sharp-boundary.pdf) and its [current estimates](paper/current-moments.pdf) are useful under their own hypotheses. With the geometric and operator assumptions of the curl theorem, a vanishing lower logarithmic average already excludes a gapless spectrum.

## A test using spatial translations

The [translation criterion](paper/nested-effects.pdf) dispenses with a separate geometric rotation law. It uses a local net, spatial uniqueness of the vacuum, bounded point forms with polynomial growth, local polar decompositions and the spatial translation law on a total family. It applies to the three spatial curls of the same momentum density. Put $\nu([0,s))=\sum_{i<j}\|\mathbf1_{[0,s)}(H)D_{ij}(0)\Omega\|^2$. For numerical $\delta,c>0$ in that paper, it suffices at a single physical energy $a>0$ to show

$$
a^{-10}\int \exp\!\big(-\delta(\log^+(E/a))^5\big)\,d\nu(E)<c .
$$

This would imply $m\ge a$. The finite upper edge still uses a nonzero vacuum complement. The last corollary gives a different test using only a window of long Euclidean times. Neither smallness estimate has been established on the calibrated trajectory. An [obstruction from free-field stress tensors](paper/stress-jets.pdf) shows why matching a fixed number of short-distance orders does not supply it.

## Thermal comparison without a phase probability

On a spatial three-torus of physical side $P$ let $a_N$ be the spacing and $T$ the positive Wilson time transfer at the coupling calibrated on the original four-cube. Use the same transfer at both time lengths. Set

$$
W_{N,P}(u)=\operatorname{Tr}(T/\lVert T\rVert)^{u/a_N},\qquad
\Psi(t)=\liminf_{P\to\infty}\liminf_{N\to\infty}
  P^{-3}\log\frac{W_{N,P}(t)}{W_{N,P}(P)} .
$$

Take the ratio before either limit. The power uses physical inverse temperature $u$, so $\Psi$ has units of inverse spatial volume. The [spatial reflection theorem](paper/spatial-tilt.pdf) compares this quantity to a measurement after a random local unitary operation in a cell of side $\ell$. For the admissible tests and matching hypotheses of that paper,

$$
\ell^3\Psi(t)\ \ge\ I_\chi-t\sum_x p_x
  \langle U_x\Omega,H U_x\Omega\rangle .
$$

$I_\chi$ is the measurement's mutual information in natural units. There is no factor for the probability of the chosen phase. A neighborhood of a supported character has positive probability even when the character itself has probability zero. A reflection argument repeats the initial test. A change of density matrix retains the denominator while controlling the energy per volume.

Under the additional stress, spectral and approximation hypotheses of Sections 5–6, $m=0$ implies that for every $\epsilon>0$ some $c_\epsilon>0$ satisfies

$$
\liminf_{U\to\infty}\frac1U \int_1^{e^U}
  \mathbf1_{\{t^3\Psi(t)\ge c_\epsilon\}}\,\frac{dt}{t}\ge1-\epsilon .
$$

Lengths inside logarithms and the lower endpoint use a fixed length unit. Thus **$t^3\Psi(t)\to0$ on a set of positive upper logarithmic density would suffice**. The conclusion also follows from the stronger all-scale upper bound $o(t^{-3})$. Neither upper bound is proved for the calibrated trajectory. The [fixed-period comparison](paper/periodic-pressure.pdf) provides control at each fixed time under trajectory estimates. It does not give the needed decay.

The hypotheses connect different Hilbert spaces. Check [spatial slab approximation](paper/axial-lifts.pdf), [thermal continuation](paper/thermal-continuation.pdf), [word matching](paper/phase-words.pdf), [phase continuity](paper/phase-continuity.pdf) and the common point fields and charges on the actual family used. The positive-column argument in Section 6 of the spatial reflection paper gives a direct bounded preparation under its stated assumptions. It needs convergence for fixed orders and the correct adjoints. The [nuclearity comparison](paper/thermal-nuclearity.pdf) gives a separate upper estimate on the local nuclear norm. A [residual entropy formula](paper/variational-entropy.pdf) involves a supremum over prepared laws, which need not equal the designated phase.

## The coupling integral

At fixed temporal lattice period $n$, let $p_n(b)$ be the thermodynamic log partition function per site with Wilson weight $\exp(-bS)$ and let $p_\infty$ be the bulk value. Put $A_n=-p_n'$ and $A_\infty=-p_\infty'$ almost everywhere. The [one-period test](paper/thermal-tuning.pdf) uses the exact identity

$$
U_n(\beta)=n^4(p_n(\beta)-p_\infty(\beta))
          =n^4\int_0^\beta(A_\infty-A_n)(b)\,db .
$$

The integrand may have either sign. Under the one-scale pressure hypothesis, Proposition 2.5 gives a sufficient upper bound using a weighted integral with one $n$ for each mesh and time window. It preserves the actual extracted couplings, including sparse meshes. The comparison with the selected phase is still needed. The [rectangular examples](paper/thermal-rectangles.pdf) show that even a uniform error of order $h^4$ per lattice site, with $h$ the mesh, can lose a massless contribution at fixed physical volume. Their dynamics are those of free fermions.

## Pressure bounds and what they leave open

[Local contractions and the low-temperature pressure of Wilson transfers](paper/axial-thermal.pdf) improves the power of the thermal upper bound under the single short-cube pressure comparison in that paper. It applies to isotropic meshes with $L/h$ divisible by four. In a fixed physical length unit,

$$
\Phi(t)=O(t^{-1/24}).
$$

The entropy per spatial volume satisfies the same bound. The upper logarithmic count per volume up to energy density $e$ is $O(e^{1/25})$. This argument allows arbitrary contractions on short arcs. Compensating phases on a finite union of spatial slabs preserve the unshifted trace of every energy level. They leave undetermined the absolute cutoff momentum origin on unobserved sectors. The proof does not assume the exterior test used in [the earlier comparison](paper/relative-thermal.pdf).

[Local spectral factors](paper/outer-cells.pdf) give a lower test under explicit phase and locality hypotheses. For a local operation of squared signal at least $\exp(-A)$ in the band $[s/2,s)$ the preparation time can be taken proportional to $A/s$. With the stated charge, thermal and selected-phase matching inputs, a zero threshold that supplies polynomial signals at every small $s$ forces

$$
\phi_{\rm all}(t)\ \ge\ \frac{c}{t^3(\log(t/t_*))^3}
$$

for all sufficiently large $t$. The additional relative momentum assumptions permit the same conclusion at zero spatial momentum. This is a lower limit in the same regulator order, with the cell size fixed first. The proved upper rate leaves room for this lower rate. To obtain a physical gap on this route one still needs an incompatible upper estimate for the very same trajectory.

## A quantitative upper bound on the thermal trace

Write $p(t,L)=(t L P^2)^{-1}\log Z(t,L,P,P)$ for the unshifted pressure. Suppose that on the original sequence of couplings the difference $p(u,u)-p(P,P)$ is bounded above uniformly for one choice of grid length $u$ in a fixed compact subset of $(0,\infty)$. This is an assumption on the Wilson systems. The [short-period result](paper/periodic-pressure.pdf) gives it under the block and density estimates specified there.

The [two-frame transfer estimate](paper/staggered-traces.pdf) bounds a sixth spectral moment and controls passage to larger covers. The [shifted-trace comparison](paper/shear-cusp.pdf) explains why a positive residual density would be inconsistent with the analytic bounds. The [angular estimate](paper/angular-pressure.pdf) gives the explicit result

$$
\Phi(t)=\limsup_{P\to\infty}\limsup_{N\to\infty}
         P^{-3}\log W_{N,P}(t)=O(t^{-1/2500}).
$$

Here $t$ is inverse temperature in a fixed physical unit. In particular $P^{-3}\log W_{N,P}(P)$ tends to zero in the successive upper limits and $0\le\Psi(t)\le\Phi(t)$. The same power holds for the entropy per spatial volume. For an **energy density** $e$ tending to zero the upper limit of the logarithm per spatial volume of the number of levels below $P^3e$ is $O(e^{1/2501})$. At any fixed **total** energy the limiting logarithm per volume is zero. Neither assertion rules out a sequence of levels tending to zero. Two independent rational programs verify the [polynomial bound](audit/README.md#pressure-bound-at-low-temperature).

This improves the earlier fixed-temperature bound. It still allows the positive $t^{-3}$ term of a massless gas. The [cylinder result](paper/cylinder-cooling.pdf) gives $O(t^{-1})$ under additional thermal Ward and response hypotheses. The gap test above requires a further improvement and a match to a selected physical theory. The [zero-mode calculation](paper/wilson-zero-modes.pdf) explains why an asymptotic at fixed spatial lattice size cannot be used on growing physical boxes without a new uniform estimate.

## Arbitrary real displacements

The [finite cover estimate](paper/shifted-covers.pdf) removes the divisibility restriction between a spatial shift and the box side. The finite inequality holds at the original Wilson coupling. Allowing all mesh approximations, put $B=\|\mathbf v\|_\infty$ for the largest absolute shift component. With the short-cube bounds of that paper the upper shifted trace density satisfies

$$
\Psi(t,\mathbf v)\le \min\{\Phi(t),(t/B)\Phi(B)\}\qquad(B>0).
$$

For $B>t$ this costs a strict fraction of a positive unshifted density. Under an additional positive lower density at $t$, the largest probability of any **total thermal momentum** is at most $(6t/L)^3+o(L^{-3})$ in the successive limits. The estimate admits escape to arbitrarily large momentum.

The [relative momentum estimate](paper/relative-thermal.pdf) uses contractions outside one fixed-width slab. It asks that below one positive energy density they cannot detect a momentum difference exceeding the sum of the two energies by a prescribed subextensive error and a positive margin. Under this additional test and the short-period bound, the heat trace profile satisfies $\Phi(t)=O(t^{-1/24})$. A radial upper comparison gives $O(t^{-2/9})$ under the same test. The exterior condition concerns a larger family than the local words in the finite-circumference result. Both powers are compatible with a massless gas.

## Tests using bounded physical periods

* [A single-length rotation estimate](paper/rotation-gap.pdf) and [three Wilson integrals](paper/wilson-cell.pdf) give a second approach. With the prescribed cell, smearing, extraction, charges and reconstruction, a smallness bound involving sixteen reflected insertions and two unmarked partition functions would yield $m>2^{-25}/h$ at one physical length $h$. The pressure correction is essential. All three integrals use the same original bare coupling and the marked integral uses the original field normalization. The number of links diverges as the cutoff is removed.
* [The phase-count comparison](paper/pressure-phases.pdf) treats an excess logarithmic partition function in physical four-volume. Under the stated observation and entropy assumptions for $g$ distinguishable states its lower limit is at least $\log g$. Its explicit upper test is a margin above $\log g$. The conclusion about a particular vacuum requires matching on the same further extraction. [Magnetic flux](paper/magnetic-plateau.pdf) explains why counting only the first eigenvalue can be inappropriate for certain central quotients. The case of an exponentially small tail beyond the first levels is conditional.

## Finite circumference and the momentum bound

[Local commutation at finite circumference](paper/circumference.pdf) gives speed at most one along each coordinate of the spatial torus after removal of the cutoff. It assumes a short-period pressure bound, separated moments and convergence on separated configurations. The argument repeats one local slab on a long cylinder at the same bare coupling. Independent displacements in a trace of alternating kernels give analyticity of the single kernel in a limiting Schatten norm.

At fixed spatial side $L$, every detected transition has $|p_a|\le e_i+e_j$ for each component of the true folded momentum difference in the limit. The energies are measured above the ground state. A common origin of momenta in each central sector gives a componentwise cone. On the cyclic space of the invariant ground state that origin is fixed. There is no assertion about absolute cutoff momentum labels in invisible sectors.

For the original thermal cube write $\Delta=e_j-e_i$ and $p$ for one component of the momentum difference. Under the additional volume-uniform hypotheses, for every fixed $\epsilon>0$ and momentum bound $K$ growing at most polynomially with $L$, the positive transition measure satisfies

$$
\limsup_{h\downarrow0}\mu_{h,L}\{|p|\le K,\ \Delta\le |p|-\epsilon\}
\le \exp(-L\epsilon/2+o(L)).
$$

Here $h$ is the mesh. The constant $1/2$ comes from testing halfway around the thermal circle. [The two diagonal continuations and an elliptic example](paper/thermal-cone.pdf) explain the limitation of using only two-point data. The example is a planar system with discrete spectra, outside the common Wilson construction.

The open estimate is [Corollary 8.2, equation (8.7)](paper/circumference.pdf#page=24). For $0<p_0<p_1$ one needs a **strictly negative** exponential rate of the integral with weight $\exp(-\tau_h(\Delta-p))$ on $p_0<p<p_1$ as $L$ grows. Here $\tau_h$ tends to $L/2-w$ for a fixed word of width $w$. The proved upper rate is zero. With the stated phase identification and one strict rate $-\eta<0$ common to a total family, the lower threshold would be at least $\sqrt{2p_1\eta+\eta^2}$ in every supported phase. This would also exclude continuous positive spectrum accumulating at zero.

## A sharp bound on measured heat

For a self-adjoint positivity preserving contraction semigroup $T_t$ and nonnegative unit vectors let $m(t)=\langle v,T_tu\rangle$. Either $m$ vanishes on the open positive ray or it is everywhere positive there. In the latter case [A sharp differential inequality for measured heat](paper/measured-heat.pdf) proves

$$
 t^2(\log m)''(t)+t(\log m)'(t)\ge\log m(t),
 \qquad t^2(\log m)''(t)\ge2\log m(t).
$$

The second bound answers [Sağlam’s Conjecture 6.1](https://arxiv.org/pdf/1808.06717#page=21) on its logarithmic domain. The factor two is optimal already on finite stochastic cycles. The finite-matrix statement [in Lean](lean/MeasuredHeat.lean) uses the matrix exponential and differentiates its measurement. The paper also proves a concentration estimate for moving a cut inside a cyclic product. Such a bound on time derivatives is compatible with arbitrarily low positive energies. A separate infrared estimate is needed for a Yang–Mills gap.

## The momentum band and the original correlation test

The [time-slice test](paper/wall-prediction.pdf) makes this missing step concrete. Use its spatial transverse traceless stress derivative and conditional mark on one sufficiently fine, fixed block lattice of physical spacing $a$. Fix $0<p_0<p_1<\Lambda$ below the allowed energy cutoff with $a\Lambda<\pi$. The angular multiplier is $\chi_0(\theta)\exp(2n|\theta|)$, with $\chi_0$ positive on $a p_0<|\theta|<a p_1$ and zero off the closed band. Let $W_n$ be the norm obtained by prediction on the two separating Wilson slices. Let $D_n$ be the norm of the prediction on the entire block future. With the precise buffers, conditional projections and order of limits in Sections 3–6 of that paper, either $X_n=W_n$ or $X_n=D_n$ gives

$$
\lim_{n\to\infty}\big(X_n+e^{-2na(\Lambda-p_1)}\big)^{1/n}
=\exp\!\left[-2a\left(\min\{\sqrt{p_1^2+M_2^2},\Lambda\}-p_1\right)\right].
$$

The verified implication of the hierarchy and charge inputs gives $\sum_n n(W_n^2+D_n^2)<\infty$ and $W_n+D_n=o(1/n)$. To finish this route, prove $\liminf_n X_n^{1/n}<1$. Equivalently, an energy margin $\epsilon>0$ above $|\mathbf p|$ on the relevant band would give $M_2\ge\sqrt{2p_1\epsilon+\epsilon^2}$ when the margin is read up to the specified cutoff. The resulting full threshold is at least half that number. Numerical fits at finitely many lags cannot prove this.

At each fixed lag first keep the finite filters, volume selectors and physical supports fixed. Use the specified cutoff extraction at fixed period, then the period extraction, then the prescribed character approximation. Local projections, angular multipliers and spectral limits are justified by the relevant theorem. The lag $2na$ grows in physical time only after the fixed-lag identities. There is no exchange of a long-time limit with removal of the cutoff.

## A spatial gradient test on the original periodic measure

The [Dirichlet form theorem](paper/spatial-dirichlet.pdf) gives a sufficient estimate that tests an entire family of observables. Fix a physical grid $d$, an energy cap $\Lambda$ with $d\Lambda<\pi$ and a band $0<p_0<|\mathbf p|<p_1<\Lambda$. Use the original Wilson four-torus at mesh $\varepsilon$, side $P$ and inverse coupling $\beta(P,\varepsilon)$. Move both slices fixed by a time reflection inward for $K=nd/\varepsilon$ steps. Let $\lambda_0(n,P,\varepsilon)$ be the infimum of the spatial gradient energy divided by the variance for sums of gauge-invariant functions of the two opposed one-step bonds at each position in these strips. The subscript zero means that advancing links receive zero gradient weight. Project to the prescribed band of grid translations.

A sufficient **missing estimate** is

$$
 L_0=\limsup_{n\to\infty}\limsup_{P\to\infty}\limsup_{\varepsilon\downarrow0}
   \frac{\lambda_0(n,P,\varepsilon)}{\beta(P,\varepsilon)\varepsilon^2}
 >p_0^2 .
$$

The limits use the same extraction as the unweighted reflected cylinder moments. Under the explicit matching, selection and totality hypotheses of Section 6, for $p_0<E_*<\Lambda$ with $E_*^2<L_0$ this would imply $\sqrt{E_*^2-p_0^2}\le m<\infty$ in the designated physical theory. The proof excludes an open band on a dense family. Nonnegative squared norms in the mixture pass to the specified character through the filtered Gram limits even when its probability is zero. Lorentz covariance then excludes every nonzero forward spectral point below the mass bound.

At finite parameters $b_0$ and $b_K$ denote the two extreme norms of the conditional expectations of the marked packet. For $b_0>0$, writing $S=\log(b_K/b_0)$, the proved inequality is

$$
 S(S+2)\ge 4K^2\,\operatorname{arsinh}^2\sqrt{\lambda_0/(4\beta)} .
$$

A Gaussian chain attains the limiting coefficient. The unconditional spatial estimate in Section 5 and the [adjacent distribution comparison](paper/compressed-path.pdf) are uniform in the length of the strips. Their lower bounds are exponentially small in spatial lattice volume at fixed inverse coupling. They do not give the strict inequality above.

A distinct [selected prediction test](paper/paired-walls.pdf) uses the same phase on all cylinders. Its finite covariance inequality has an exact remainder of three nonnegative terms. The physical test in Section 5 requires a strict upper bound on a variance-weighted covariance integral. The [stationary observation identity](paper/seam-pressure.pdf), [single-step reduction](paper/rank-one-transfer.pdf) and [stationary cylinder comparison](paper/cylinder-lines.pdf) require their own spectral matching in a continuum application.

## A single time step and the order of limits

The [one-step theorem](paper/temporal-gradients.pdf) replaces the additive test by a sequence of tests on individual bonds. Pair the two opposite steps between each successive pair of walls. Use the **actual marginal** of the original periodic system, integrating out the complementary arcs. Let $\kappa_j$ be the lower bound on the energy divided by variance for all gauge-invariant tests on bond $j$ in the prescribed band. The energy is twice the sum of the two spatial gradient energies plus the angular form of Section 1, which can also be omitted. Let $A_\beta$ be the Casimir factor of that paper. The norm of prediction through this one step is at most $(1+A_\beta^2\kappa_j/(2\beta))^{-1}$.

Under the matching, continuity, totality and nontriviality assumptions of the final section of that paper, a sufficient **missing inequality** is

$$
\limsup_{n\to\infty}\limsup_{P\to\infty}\limsup_{\varepsilon\downarrow0}
\frac1{nd}\sum_{j=0}^{nd/\varepsilon-1}
\log\!\left(1+\frac{A_\beta^2\kappa_j}{2\beta}\right)>p_0 .
$$

The two sides have units of inverse length. A strict rate $E_*$ between $p_0$ and the smaller of the displayed upper limit and $\Lambda$ would imply a physical threshold at least $\sqrt{E_*^2-p_0^2}$. The agreement with the designated character must be checked in the same construction.

The [fixed-size expansion](paper/transverse-edge.pdf) gives a positive first energy correction in a different limit. For each fixed spatial side $N$, fixed nonzero lattice momentum $p$ and fixed level index $j$, the energy in inverse time steps is

$$
 2\operatorname{arsinh}\sqrt{\sum_i\sin^2(p_i/2)}
   +\frac{\nu_j(v_p)-\mu_1}{N\beta^{1/3}}
   +o_N(\beta^{-1/3}).
$$

The matrix-model coefficient has a positive lower bound even at unit speed. In the physical problem $N=P/\varepsilon$, the lattice momentum varies with $\varepsilon$, and the energy must be divided by $\varepsilon$. Even the displayed correction from a bounded coefficient would have physical size $O(1/(P\beta^{1/3}))$. The fixed-size remainder has no such uniform bound.

## What the gauges control

For fixed lattice data, [Gaussian frames](paper/gaussian-frames.pdf) give a simultaneous bound on link lengths at every threshold. For compact simply connected groups the sum of fourth powers is at most $C(E+H^{-1})$ in dimension three, with $E$ the sum of squared plaquette defects and $H$ the side in lattice units. In dimension four the weak fourth power is at most $C(E+1)$. The [continuum theorem](paper/global-gauges.pdf) treats classical connections on a smooth bundle. It gives a corresponding estimate with an explicit finite exceptional set and an optimal order of growth in curvature energy. Typical quantum fields need not satisfy a bounded classical energy condition.

For the Wilson law, [first visits](paper/bridge-block.pdf), [dyadic transport](paper/dyadic-bridges.pdf) and [three replicas](paper/replica-bridges.pdf) give successive comparisons to the ground projection. In the last comparison the absolute logarithm of the ratio is bounded by $C H^3\beta^{-1/4}$ for compact connected semisimple groups at large $\beta$, $H\ge C\beta^{3/2}$ and powers at least $C\beta^{15/4}$. For nonzero momentum there is a [translated endpoint comparison](paper/moving-front.pdf) with a [variance bound for strips](paper/translated-strip.pdf). Under the indicated growth assumptions the translation has logarithmic cost $C H^3\beta^{-1/2}(\log\beta)^{9/2}$. These costs grow when the regulator is removed on the logarithmically tuned sequence. Neither bound supplies the strict physical inequality above.

## A short circle and the low spectrum

Consider the gauge-projected isotropic $\mathrm{SU}(q)$ Wilson transfer on a spatial torus of sides $H,H,R$ in lattice units. Here $H$ denotes a period. Divide by the top eigenvalue and use energies per lattice time step. Take fixed $q$, $\beta\to\infty$, $4\mid H$, $H\ge C\beta$ and

$$R^4\log^{20/3}(2\beta)=o(\beta).$$

Let $E_a$ be the first energy in each nontrivial center character in the short direction and put $S=H^2\sqrt\beta/R^2$. The [interface estimate](paper/sharp-interface.pdf) and the [cyclic comparison](paper/cyclic-interface.pdf) give

$$
-\log E_a=(d_R+o(1)) S,\qquad
-\log E_{\rm gap}=(d_R+o(1))S,\qquad
E_{\rm inv}\ge \exp[-o(S)].
$$

Here $E_{\rm inv}$ is the first positive center-invariant energy. There are precisely $q$ levels, including the vacuum, below $\exp(-c S)$ for suitable fixed $c>0$. The integral $d_R$ is specified in the interface paper. As $R\to\infty$ it tends to $(2\pi^2/3)\sqrt{2/3}(q-1)/q$. [Ratios of splittings](paper/center-cycle.pdf) use additional crossing estimates. The [fixed-circle Hamiltonian result](paper/neutral-volume.pdf) uses continuous time and its own couplings.

The [root formula](paper/center-root.pdf) extends the logarithmic comparison to every nontrivial compact connected semisimple group in a fixed faithful representation. The energy in character $\chi$ is governed by the least action of a central displacement detected by $\chi$. For trivial center the theorem gives a subexponential bound on this scale. There is no assertion of a strictly positive uniform edge in the center-invariant space.

The distinction between a global center character and a local field is essential. A [winding observable](paper/center-levels.pdf) can detect charged levels. Center-invariant observables applied to the periodic ground state have zero component in those characters. A [compression to one disk](paper/center-pairing.pdf) compares many levels and resolves a contribution from the variance of phase means. Identifying the designated four-dimensional phase requires more.

The [pressure upper bound](paper/holonomy-pressure.pdf) and [lower comparison](paper/cold-bridges.pdf) recover the leading free thermal coefficient in a growing short-period regime. On the logarithmically tuned trajectory with spacing $a$, the above range forces $aR\to0$. A fixed physical inverse temperature instead needs $R$ of order $1/a$, with large physical times taken after cutoff removal. In addition, physical energies require division by $a$. Neither the lower bound for $E_{\rm inv}$ nor the comparison of the small energies supplies the uniform physical interval required here.

The [harmonic extension](paper/harmonic-transfer.pdf) reduces the logarithmic error in comparison to the ground projection to $C H^3\beta^{-1}\log^9\beta$ on the cube for $H\ge C\beta^{42}$ and time lengths at least $C\beta^{39}$. The error is still extensive. The [local Maxwell estimate](paper/coulomb-score.pdf) concerns smooth probes in boxes on scales that also shrink in physical units.

## Local tests and charged states

For large dyadic $L$, $\beta\ge L^{480}$, spatial periods at least $16L^{10}$ and $1\le r\le cL$, [the local projection estimate](paper/local-compression.pdf) gives the optimal order $(r/L)^4$ for the norm below energy $1/L$ of a centered unit-variance observable in a cube of side $r$ acting on the ground state. This holds for compact connected semisimple groups. It includes arbitrary square-integrable tests and is uniform in the larger spatial volume. Along logarithmic tuning $hL$ tends to zero, so these cubes cannot replace a dense family with support of fixed physical size.

A [separate graph Hamiltonian](paper/charged-stars.pdf) with a compact link and a noncompact adjoint variable has an energy cost uniform in the strength of the magnetic potential per charged vertex incident to a non-loop edge. Even at unit velocity this cost is extensive. Physical singlets carry no local gauge charge. This estimate gives no increment above the scalar bottom for those states.

## Observation estimates for the pressure

The [common observation formula](paper/common-observations.pdf) uses identical records on a connected temporal cover and disjoint copies. It controls both ends of a signed integral. The [local inverse](paper/plaquette-inverse.pdf) and [winding bound](paper/bianchi-winding.pdf) account for the central ambiguity and the differential of the plaquette map. [Finite quotient observations](paper/finite-quotient.pdf), [sublinear precision](paper/sublinear-pressure.pdf) and [sparse line transports](paper/tree-pressure.pdf) reduce the remaining interval further under their respective size and coupling hypotheses.

The [thermal slab calculation](paper/bridge-fisher.pdf), [one-link observations](paper/slice-revelation.pdf), [heat on a gauge graph](paper/gauge-heat.pdf) and [orbit information estimate](paper/orbit-heat.pdf) give separate conditions for cooling. The information about a remote slice can vanish while information about the observed orbit diverges. The required bound on growth of the prediction gradients up to that heat time is open. [Three-period tests](paper/pressure-chords.pdf) and [shifted spectra](paper/shifted-spectra.pdf) give further comparisons and examples.

## Other ways to test the conclusion

* [Selected-phase correlations](paper/phase-threshold.pdf) require a common positive exponent on a determining family. The constants and onset times can depend on the word. The [marker construction](paper/marker-cost.pdf) explains the possible cost at a character of probability zero.
* [Opposite wedges](paper/wedge-angle.pdf) give the exact norm of a variational covariance over Hermitian words across a fixed positive separation. A uniform strict deficit below one would establish a gap. A finite collection of probes cannot upper-bound this supremum.
* [Dilatations](paper/trace-threshold.pdf) and [the stress density](paper/infrared-density.pdf) give low-energy identities under a positive trace threshold and the stated charge and reconstruction conditions. A [quadratic current calculation](paper/casimir-boundary.pdf) separates the two leading dilation labels under a restricted set of commutators.
* The [scalar-pair argument](paper/uv-windows.pdf) propagates a short-distance lower bound for the shear component under the stated graded hierarchy hypotheses. The [free-field example](paper/trace-threshold.pdf) shows how the single trace can have a gap while a difference of trace pairs already sees arbitrarily small positive energies.
* [Wilson plaquette domination](paper/plane-covers.pdf) controls sparse defects in the actual Wilson transfer. [Loop counterexamples](paper/forest-gauge.pdf) distinguish finite collections of area estimates from a bound on the neutral spectrum. Their comparison actions differ from the calibrated homogeneous Wilson action.

## Reproduce the package

Run from this directory with Python 3.10 or later.

~~~sh
python3 verify.py
python3 verify.py --inventory-only --papers
python3 verify.py --inventory-only --lean
~~~

The first command checks digests, the archive contents, local Lean source scans and the finite controls. The others need [pdfLaTeX](paper/README.md) and the [pinned Lean dependencies](lean/README.md), respectively. Use `--match` for byte comparisons with the release TeX stack. The standard AMS articles are accompanied by self-contained source archives in [paper/arxiv](paper/arxiv/). No journal or arXiv submission is implied.

The [finite moment checker](moments/README.md) has its own 11 tests. Run `python3 -B -I -S moments/test_moments.py -v`. A compatible truncated sequence may come from a measure whose support reaches the endpoint. The checker answers a finite feasibility question.

The [contribution record](audit/credits.md) credits the research direction, original work, independent specialist checks and inherited sources. The [earlier notes and results](earlier-investigation.md) preserve the historical statements and pilot data. No priority determination or human peer review is claimed.
