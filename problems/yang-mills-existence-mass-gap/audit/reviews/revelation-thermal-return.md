# Slice information and thermal comparison

I verified Stack+ packet ce264ccbe760c7ca7436a25dd875f94005ea2f13184ba9a2212ea92f1b2c2bda in work/dynamics-resume, including slice-revelation.md at SHA-256 4768960a6993b7cf8dd54ce684716d6c49244d5a558e1007ef422f7a5d20b311. The trace comparison, noisy slab estimate, finite one-link moment approximation and scaling pass under the stated finite-system hypotheses. The intermediate information estimate remains open. I did not rely on any infinite-volume spectral assertion.

## Trace and information

The law of the antipodal pair has density $K_{N/2}^2/W(N)$. Its affinity with the product of its marginals is at most $W(N)^{-1/2}$ by testing $K_{N/2}$ against the normalized square root marginal. Jensen for the negative logarithm gives the claimed lower bound. For the closed slab the internal distance is $d=2L+1$ and the connecting lengths are $M,M+1$. Put $f(x)=\sqrt{K_M(x,x)}$. Both connecting kernels are bounded by $f(x)f(y)$ by positivity and the contraction, pointwise using continuity of transfer kernels. The resulting domination is by a product finite measure of mass at most
\[
 W(N)^{-1} \langle f,K_d f\rangle\|f\|_2^2\le W(M)^2/W(N).
\]
This uses spatial endpoints and integrates all internal variables. Against its normalization, the logarithm of the mass dominates KL and hence mutual information. Dropping the final advancing links without enlarging the slab would give the wrong connector length. For the single slice only, the connectors are both of length $N/2$.

The one-slice pure-state mixture has trace one, since the squared norm of each unnormalized vector equals $K_N(x,x)$. The cyclic product of kernel overlaps contains every normalization $K_N(x,x)$ once and cancels it against the one-copy prior density. Thermal constants cancel between the cover and $k$ copies. At fixed regulators the overlap minimum is strictly positive by compactness and strict kernel positivity, so there is an integrable deterministic bound on the logarithm at this stage. The bounded signal suffices for conditional Gaussian information differentiation. Data processing and lower semicontinuity on $Y_S/S$ recover the noiseless limit at these fixed regulators.

## Noisy slab

In the chain over previously fixed spatial links, conditional marginals for the remaining root under either exterior are mixtures of the same one-link kernels with varying staples. Adjacent prior fixed links cannot enlarge the graph of possible disagreement paths. A good-link total variation diameter $C\beta/\sqrt S$ follows by integrating the derivative of a tilted expectation and centering the observable in the exponent at its nearest group element. A path reaching the exterior needs at least $L$ exposed links. For adaptive exposure, condition on the first vertex from any prescribed finite set that is exposed. Repeat the argument for the remaining vertices to bound the probability that every vertex in the set is exposed and disagrees by the product of the diameters. Sum over self-avoiding prefixes. The bad-noise events for a prescribed path are independent in the original observation law. Averaging the uniform bound therefore gives expected root total variation $O(e^{-cL})$ with a sufficiently large constant in $S\ge C(1+\beta)^2$. The log likelihood ratio is at most $C\beta$ in absolute value because the root observation factor is common to both conditional densities. This proves the stated $C n\beta e^{-cL}$ bound.

A uniform prefactor $C n e^{-c'L}$ is also valid. If the root noise is good, center the root staple at the nearest element $u_0$ to its observation divided by $S$. For the zero-staple root density $r$, the tubular comparison gives
\[
 \int \exp(C\beta d(u,u_0))(1+S d(u,u_0)^2)\,r(u)\,du\le C'
\]
at the specified threshold, using the bi-invariant Riemannian distance. A lower normalizing bound follows by Jensen or a ball of radius $S^{-1/2}$. Every conditional or mixture $p$ satisfies
$|\log(p/r)|\le C+C\beta d(u,u_0)$ and $\int d^2p\le C/S$. For any two such mixtures $p,q$ their symmetrized KL is bounded by
\[
 (2\,\mathrm{TV}(p,q))^{1/2}
 \left(\int (p+q)\log^2(p/q)\right)^{1/2}
 \le C\sqrt{\mathrm{TV}(p,q)} .
\]
On a bad root, use $C\beta\,\mathrm{TV}$ and Cauchy–Schwarz in the original law, since $\beta\sqrt{\Pr(\text{bad root})}$ stays bounded. No independence of that event from the total variation is needed. The one-link high-noise-precision tail for observing just $X$ follows separately by integrating $C\beta^2/s^2+Ce^{-cs}$, using the second moment for each interpolated staple.

## Moments and limits

Use the real and imaginary parts of all matrix entries as real coordinates. Restricting to the real parts alone can miss the Wilson tilt. The polynomial space is left invariant, so the projection kernel has constant diagonal equal to its rank $r$. Cauchy–Schwarz gives the bound $\sqrt r$ on its uniform operator norm. For each normalized one-link law Taylor's theorem gives uniform approximation error at most $e^{12\beta}(6\beta)^{m+1}/(m+1)!$ under the standard normalized Wilson inner product. Mixtures preserve the estimate and projecting adds a factor at most $1+\sqrt r$. A sufficiently large constant in $m\ge C(1+\beta+\log(1/\varepsilon))$ absorbs this polynomial factor. The shifted entropy integrand is convex on the range of both projections, and conditioning on $S$ commutes with projection. Near zero integrate $|1+\log u|$ over an interval of length $3\varepsilon$, elsewhere use the uniform bound on the original density. This yields the claimed absolute error. The number of moments is polynomial per link. Their conditional dependence on all other observations is unrestricted.

At fixed physical $P,T$ the entropy and low-observation errors after division by $P^3$ are bounded by powers of $\log(1/h)$ times $h^2$ and $h^{4\delta}$, respectively. The high-precision, erasure and long-chain errors have the factor $h^{-3}\exp(-c\log^2(1/h))$ up to logarithms. All vanish before either physical limit. The comparison with $\phi(T/4)$ only needs that the even grid times for $T/4$ are eventually at most $M$, automatic on a common extraction with $hN\to T$. The same transfer and bare coupling are essential. This comparison is between upper envelopes. An assumption only on a liminf needs a simultaneous extraction attaining the relevant shorter-time upper bounds.

## Discriminating tests

Run python3 -IB work/trace-resume/revelation_thermal_check.py, SHA-256 755975789ac60e261dd306377094b0ec9592e318105c8daeb49302d654fabffe. Rational transfer tests use nonconstant diagonal returns for 54 positive two-state contractions. Replacing $M$ by $M+1$ fails pointwise in 108 cases. Numerical controls check the associated entropies, 16 Fourier conditional density pairs and 25 good-root interpolation tests on a circle. Omitting the sine coordinates fails all 16 tests. These controls do not verify the Wilson pressure asymptotics.
