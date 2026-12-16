# Gaussian revelation of one Wilson slice

I verified Stack+ packet ce264ccbe760c7ca7436a25dd875f94005ea2f13184ba9a2212ea92f1b2c2bda under work/dynamics-resume at slice-revelation.md SHA-256 4768960a6993b7cf8dd54ce684716d6c49244d5a558e1007ef422f7a5d20b311. The single-slice posterior, small-channel expansion and omitted-tail argument pass. Below is a sharpening of the last bound by using the intrinsic Wilson score. I have not audited the separate slab disagreement argument here.

## Posterior and small channel

With the specified matrix inner product the embedded link norm is constant. The density tilt at time $s$ is therefore proportional to the exponential of the linear pairing with the observation. The past of the Brownian experiment given its terminal value is an independent Brownian bridge plus the linear interpolation to that value. This justifies the single-time posterior and the information monotonicity. The slice density is $K_N(x,x)/W(N)$, and integration of the two half-kernels on the other side recovers $K_N$ in their overlap. Expanding the trace of the posterior density matrix to the $k$th power cancels each diagonal square root twice and gives the claimed partition functions, with one copy of the same record at each marked slice. The normalized vectors depend continuously on the compact slice with strictly positive pair overlaps at fixed system. This gives the integrable bound on the logarithm. The classical mutual information formula also follows independently by subtracting the conditional and the unconditional Gaussian channel identities. The limit at infinity uses data processing and lower semicontinuity for the rescaled observation.

For the uniform small-$s$ upper bound, average gauges at both endpoints and all observed nearest neighbors, keeping the rest of the gauges fixed. The prior, also under conditioning on the remote slice, is invariant under these gauges. Every graph of at most three distinct edges containing the root is a forest. In its root component a path between two pinned vertices requires at least four edges in the component, including the root. Thus the root Haar variable is independent of the other factors on the distinct edges. A disconnected component meeting two pinned vertices need not have independent Haar factors internally, but it is independent of the root component and cancels in the normalized derivative. Repetitions of the root give exactly its single-link tilt coefficients. The bounded local number of factors gives a cubic remainder controlled by a constant times the cube of the sum of incident data norms, uniformly in the pinned configuration. Its expected square is $O(s^3)$ by Gaussian moments.

At each fixed system one may differentiate the entire normalized likelihood. A degree-three difference requires the root and three other distinct links in one cycle; all such length-four cycles are elementary plaquettes. The three distinct arguments give six identical terms canceled by the factorial in the Taylor expansion. The connected derivative is the centered four-link tensor, since all proper subsets of the four links have product Haar law, also conditionally on the remote slice. Use a common fixed orientation and real orthonormal coordinates in the normalized matrix inner product. At leading order $Y/\sqrt{s}$ is the independent standard Gaussian vector. Products for distinct triples are orthogonal because a distinct edge occurs singly. Each plaquette contributes at its four roots. The coefficient of the integral is therefore $(1/2)\cdot 4\int_0^S s^3\,ds=S^4/2$ multiplying the sum of the mean squared conditional tensor differences.

## High channel and a sharper tail estimate

The stated covariance bound follows from a uniform tubular neighborhood of the compact embedded group. For any center in a sufficiently small tube the squared Euclidean distance minus its minimum is comparable to squared distance from the nearest point, first by the normal chart and then by compactness away from it. Haar volume estimates therefore give the conditional $k$th absolute moment $C_k s^{-k/2}$ about the nearest point for $s\ge1$. The conditional Wilson staple contributes a uniformly bounded matrix times $\beta/s$ to the center. On good noise the whole interpolation segment remains in the tube for $s\ge C(1+\beta)$. The covariance and the exponential bad-noise error then imply the claimed tail.

In fact the polynomial part of the omitted tail can be reduced from order $n\beta^2/S$ to $n\beta/S$. Write the conditional link density at fixed exterior as proportional to $\exp(\beta\langle D,\rho(u)\rangle)$ with $\|D\|\le C$. Give the group the induced metric, whose volume is proportional to Haar. Let $\Pi_w$ project onto the tangent space at the embedded point $w$. Integration by parts on the group gives
\[
 \beta^2\mathbb E\|\Pi_{\rho(U_e)}D\|^2
   =-\beta\,\mathbb E\Delta\langle D,\rho(U_e)\rangle
   \le C\beta .
\]
This holds conditionally on the exterior and hence unconditionally. On good noise let $w_0$ be the nearest point to $Y_e/s$. Smoothness of the tangent projections gives
$\mathbb E[\mathbf1_{\rm good}\|\Pi_{w_0}D\|^2]\le C(\beta^{-1}+s^{-1})$ for $\beta>0$. For $w_t$ the nearest point to $Y_e/s+t\beta D/s$, first vary only the component normal at $w_0$. The nearest point stays exactly $w_0$ since the center is still in its normal fiber inside the tube. The remaining perturbation and the bounded derivative of the nearest-point map give
\[
 |w_t-w_0|\le C(\beta/s)\|\Pi_{w_0}D\|,
 \qquad \|\Pi_{w_t}D\|\le C\|\Pi_{w_0}D\| .
\]
In the covariance derivative of the tilted mean, the linear statistic differs from its value at $w_t$ by at most
$\|\Pi_{w_t}D\|\,\|\rho(u)-w_t\|+C\|\rho(u)-w_t\|^2$ by a uniform second-order chart estimate. Using the second and third absolute moments, the mean difference from the zero-staple mean is at most
\[
           C\beta\big(s^{-1}\|\Pi_{w_0}D\|+s^{-3/2}\big).
\]
The zero-staple mean is common to the two posteriors. Average the two differences by conditional Jensen against their respective exterior distributions. Each posterior draw has the original joint law with $Y_e$ after averaging. To avoid conditioning a posterior draw on the original input's good-noise event, first apply Jensen to the unconditional squared difference conditional on the data, and then use the good-noise event belonging to the corresponding joint sample. On its complement the means have bounded norms and the probability is $O(\exp(-cs))$. Thus the integrand per link is at most $C\beta s^{-2}+C\exp(-cs)$ when $s\ge C(1+\beta)$. Integration gives the advertised improvement, with $\beta=0$ immediate by independence.
