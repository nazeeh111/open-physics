# Recovery below a fixed fraction of the cap

I verified Stack+ e4e59a2cb95de4b87156d5bc2dd965e33255c7d2ec8fd7c5b3103b814398271a at the project root. The reviewed work/channel14/alias-recovery.md had SHA-256 568207a0a8a9bb79c01227ce5821f14b464ce5cd14e186dd849a4450572e711d. Sections 1 through 4 pass under the stated matching, cooling and support assumptions. A strip comparison below gives an explicit fraction at least 0.817 of the cap when \(d\Lambda\le\pi/4\), approaching one as \(d\Lambda\to0\). A nonnegative joint measure with the required analytic tails shows why preservation all the way up to the cap is false for these analytic assumptions alone.

## Temporal substitution and spatial cuts

For the exterior arc comparison take a full slab insertion \(A\) with pointwise \(|A|\le P^\ell\). Hilbert--Schmidt Cauchy with \(P^{N/2}(I-P^\ell)\) and \(P^{N/2-\ell}A\) gives the first error. The square of the first norm is bounded by \(\operatorname{Tr}P^N(I-P^\ell)\), using \(0\le P\le I\) as forms. The square of the second is bounded by \(\operatorname{Tr}P^N\) by pointwise domination in its trace with the nonnegative integer power \(P^{N-2\ell}\). This uses no operator order between \(AA^*\) and \(P^{2\ell}\). The pointwise diagonal upper bound on \(P^N\) gives a nonnegative difference to the tensor product, whose total mass excess is at most \(1-Z(L+\ell h)/Z(L)\). One forward period increment suffices by bounded convergence in probability of \(\exp(-T E)\) for each fixed \(T\). The same variation argument applies to arbitrary translates of both marks simultaneously and Parseval on each path gives the claimed Fourier \(\ell^1\) estimate.

On a spatial circle with two complementary gaps \(k-\alpha,N-\alpha-k\), the transfer eigenbasis terms contain \(x^{k-\alpha}y^{N-\alpha-k}\), after relabeling the two indices if needed. At \(k=w_h\) and \(k=N-w_h\) their absolute sums divided by the partition function are at most one by Cauchy and the two self-reflected estimates. If \(x\le y\), divide by the monomial at the first endpoint to obtain \((x/y)^{k-w_h}\), which is the exponential at rate \(h^{-1}\log(y/x)\). If \(y<x\) use the other endpoint and the reciprocal ratio. Both gaps can be taken positive throughout. Zero eigenvalues then contribute zero. These estimates remain true for all fixed temporal powers with the same total variation bound. Extract the two finite complex measures on the one-point compactification of the rate half-line. At any physical position strictly beyond the right threshold, a rate escaping to infinity in the first measure gives zero. For the other measure, whose distance grows like L, the difference between the values at any two bounded right-tail positions is \(O(1/L)\) by \(\sup_{u\ge0}u e^{-tu}\le1/(et)\). Thus it contributes just a constant on this side after extraction, representable by an atom at rate zero. This constant need not equal the weight at zero of the unsmoothed limiting rate measure. Treat the opposite side in the same way. A common subsequence for all integer moments is enough.

## Compactification, Fourier inversion and escaped mass

Use the coordinatewise compactification \((p_i,e^{idp_i})\) in \([-\infty,\infty]\times S^1\), with the actual Brillouin representatives, and \(u=\lambda^n\) for energy, weighted by \(\lambda^n\). Compactness and the matched torus Fourier moments identify the pushforward to \(S^1\times[0,1]\), or to all three circles jointly, by uniform polynomial and trigonometric approximation. Its positivity is inherited from the surrogate. The weak limits on individual axes are the projections of this same joint limit. The folded-cone condition in three dimensions implies the coordinate restriction for each of them.

If \(v\) is smooth and compactly supported on the open spatial tail, the lattice transform
\(h\sum_k v(kh)e^{ipkh}\) has the uniform bound \(C_s(1+|p|)^{-s}\) for \(|p|\le\pi/h\) by summation by parts. For bounded momenta it converges locally uniformly to the ordinary transform. Thus pairing the lattice characteristic functions with \(v\) retains exactly the finite momentum component. The difference of the bounded original and surrogate characteristic functions tends to zero by the same path estimate. Equicontinuity on each compact subinterval of the open tail, or the extracted Laplace formulas, identifies the finite part there pointwise. This is valid also at every sampled point \(dm\) outside the threshold. At such points the matched coarse Fourier coefficients coincide with the value of the finite part. They therefore vanish for the escaped part.

Using inverse Fourier normalization \(1/(2\pi)\), the central interval contributes an entire function bounded on each horizontal strip. A tail \(\int e^{-t(x-R_0)}d\sigma_j(t)\) contributes
\[
    \frac{e^{-ipR_0}}{2\pi}\int\frac{d\sigma_j(t)}{t+ip}
\]
away from the imaginary axis, by first damping the integral in x. The opposite tail has both signs reversed. The kernel denominators are bounded below by \(|\Re p|\). On any fixed compact subset of either half-plane the resulting holomorphic functions have a common bound independent of j. The limit in the distributional Fourier inversion on the real line away from zero is justified by the common bound on compact test supports. A possible atom at p=0 remains harmless. The finite part is a positive measure and hence these continuous real-axis densities are nonnegative.

The folded escaped measure has zero Fourier coefficients outside the finite list \(|dm|\le R_0\), so its density is a trigonometric polynomial with degree independent of j. On any nonempty arc of \(|p_{\rm fold}|\ge\Lambda\), positivity and the cone hypothesis bound its \(L^1\) norm by \(Ce^{-(j-1)\tau\Lambda}\). The restricted \(L^1\) functional is a norm on the polynomial space by uniqueness on an open arc. Equivalence of finite-dimensional norms now gives the same estimate on the total escaped mass. Since the weighting at moment j is \(u^{j-1}\) against a single positive joint measure, a positive mass on \(E\le\Lambda-\epsilon\) would contradict this bound. The extraction precedes \(j\to\infty\).

## A sharper explicit angular bound

Set \(P_0=2\pi/d\), \(D=P_0-\Lambda\ge7\Lambda\), \(p_m=mP_0\) for \(m\ne0\), and \(A=(j-1)\tau\Lambda\). On both real intervals
\[
    p_m+[-D,-\Lambda],\qquad p_m+[\Lambda,D],
\]
the folded coordinate has absolute value at least \(\Lambda\). Their integrals against the finite density \(F_j\ge0\) are \(O(e^{-A})\), including when the endpoints lie exactly at the cap. The complex disk of radius D about \(p_m\) stays at distance at least \(\Lambda\) from the imaginary axis. In fact all derivatives of every fixed order are uniformly bounded on both intervals, using a slightly larger disk.

For any fixed integer s≥1 this improves to \(\sup F_j\le C_s e^{-As/(s+1)}\) on both closed intervals. At each point take a one-sided segment of length \(b=e^{-A/(s+1)}\) inside its interval for large j. Approximate by the Taylor polynomial of degree \(s-1\) there. Evaluation at zero of a polynomial on the unit interval is bounded by \(C_s\) times its \(L^1\) norm. Rescaling, the estimate is \(C_s(e^{-A}/b+b^s)\), since the original density is nonnegative. This recovers an arbitrarily large fraction of the full exponent at the boundary without any uniformity in s.

Let \(B=\operatorname{arcosh}(D/\Lambda)>0\) and use \(p=p_m+\Lambda\sin w\) on the rectangle \(|\Re w|<\pi/2,\ |\Im w|<B\). Its image lies in the disk since \(|\sin w|^2=\sin^2(\Re w)+\sinh^2(\Im w)\). Each vertical edge maps onto one of the controlled real intervals. On horizontal edges we only need the common boundedness. The following nonnegative harmonic function majorizes the harmonic measure of the two horizontal edges
\[
 V(w)=\frac4\pi\Re\left(\arctan(e^{-B+iw})
                          +\arctan(e^{-B-iw})\right).
\]
Use the analytic arctangent in the open disk. Its real part is nonnegative on the right half disk, zero on the imaginary diameter and \(\pi/4\) on the open right semicircle, by the logarithmic formula. Thus \(V=0\) on the vertical edges and \(V\ge1\) on the horizontal ones away from corners. The comparison with \(\log|F_j|\) is valid by the maximum principle since all functions are bounded above and finitely many boundary corners have zero harmonic measure. Equivalently, add a small positive multiple of the sum of minus the logarithms of the distances to the four corners, plus a constant making it positive, before applying comparison and then decrease the multiple to zero.

For real \(|w|<\pi/2\), \(\Re\arctan(r e^{iw})\le\arctan r\), from the explicit formula in terms of \(2r\cos(w)/(1-r^2)\). Consequently on the target real interval \(|p-p_m|\le\Lambda\) the two-constants estimate gives decay with exponent at least
\[
 A\frac{s}{s+1}\left(1-\frac8\pi\arctan(e^{-B})\right)
 = A\frac{s}{s+1}\left(1-\frac4\pi\arcsin(\Lambda/D)\right).
\]
This is positive uniformly at \(\Lambda/D\le1/7\). First take \(j\to\infty\) at fixed s and m. Then vary s to conclude that the positive joint measure gives zero weight to every nonzero alias below \(c\Lambda\), with \(c=1-(4/\pi)\arcsin(\Lambda/(2\pi/d-\Lambda))\ge0.817\). The number of m's is countable, so no uniformity over the disks is needed. Combining the three coordinate conclusions removes all aliases and all escaped coordinates there. At fixed d this argument controls a strict fraction. If the same joint matching and cone assumptions are available for arbitrarily small d with fixed cap and consistent identification, the fraction approaches one.

## Why analytic tails and positivity do not preserve the full cap

Take \(P_0=2\pi/d=8\Lambda\), \(\sigma=999\Lambda/1000\), \(b=\sigma/(2P_0)\), and on one spatial axis put
\[
   E(p)=b\big(|p|+P_0^2/|p|\big),\qquad
   d\mu(E,p)=C |p|\,\widehat g(p)^2\,dp\,\delta_{E(p)}(dE).
\]
Choose a real even smooth \(g\) supported in \([-R,R]\) with \(\widehat g(P_0)\ne0\), and \(C>0\) small. This is a finite nonnegative joint measure. The minimum of \(E\) is \(\sigma\), attained at \(p=\pm P_0\), and the function decreases to that minimum on the positive half-axis and then increases. Both values at \(P_0\pm\Lambda/2\) are strictly above \(\Lambda\). Thus \(E<\Lambda\) occurs only where the folded coordinate has modulus less than \(\Lambda/2<E\), and all the resulting nonzero low weight belongs to nonzero aliases. For a larger period in momentum use \(\sigma\) closer to \(\Lambda\), chosen so the same two boundary inequalities hold. The displayed numerical value \(999/1000\) is for \(P_0=8\Lambda\).

For every positive integer j the density on the right half-plane is
\[
          C z\,\widehat g(z)^2
              \exp\{-j\tau b(z+P_0^2/z)\}.
\]
It is uniformly bounded on compact subsets there since \(\Re(z+P_0^2/z)>0\). On the negative half-plane reflect by \(z\mapsto-z\). For real \(x>2R\), rotate the Fourier integral over \(p>0\) to the positive imaginary axis. The small quarter-circle integral vanishes by the factor z and the exponential modulus bound. On large quarter-circles, integration by parts in the compact support gives \(|\widehat g(z)|\le C_k |z|^{-k}e^{R|\Im z|}\). The negative half-axis gives the complex conjugate for real x. The resulting tail equals
\[
 -2C\int_0^\infty t\,\widehat g(it)^2 e^{-tx}
                  \cos(j\tau b(t-P_0^2/t))\,dt.
\]
These are exactly Laplace tails with total variations uniformly bounded after any fixed positive buffer outside \(2R\), on both sides. All of the angular smallness and joint positivity hypotheses at the level of the limiting measures therefore permit spurious weight at energy strictly below the cap. Direct products with zero momenta in the other two coordinates give the coordinatewise counterexample in three dimensions.

There is a two-direction reflection-positive Gaussian realization. Use the covariance in spatial and time frequencies
\[
       \frac{p^2+P_0^2}{p^2\omega^2+b^2(p^2+P_0^2)^2}.
\]
At fixed nonzero p the inverse time transform is \(e^{-E(p)|t|}/(2b|p|)\). Smearing the spatial derivative by g gives the desired spectral weight after multiplication by a constant. At fixed \(\omega\ne0\) let \(r_+r_-=P_0^2,\ r_+-r_-=|\omega|/b\) with \(r_\pm>0\). Then the same covariance is
\[
       b^{-2}\left(\frac{\alpha}{p^2+r_-^2}
           +\frac{1-\alpha}{p^2+r_+^2}\right),\qquad
       \alpha=\frac{P_0^2-r_-^2}{r_+^2-r_-^2}\in(0,1).
\]
At zero temporal frequency the expression is a single positive pole. These representations give reflection positivity in either axis by the positive exponential decomposition at each transverse frequency. Finite polynomials or bounded functions of the Gaussian field inherit positivity by the exponential expansion on the two halves. The derivative-smearing observable at fixed time is defined in mean square by the integrability of \(|p|\widehat g(p)^2\). For a bounded observable take its sine after real rescaling. For jointly Gaussian real \(X,Y\) of common variance v the sine correlation is \(e^{-v}\sinh(\mathbb E XY)\). Its positive odd convolution expansion keeps the linear low-energy contribution, while every higher term has energy at least \(3\sigma>\Lambda\). Shifting the test a fixed positive time to clear the reflection plane introduces only extra heat weight. This shows that even directional reflection positivity of an auxiliary Gaussian model cannot repair the general analytic implication. This model is not a Wilson trajectory and is not asserted to obey the local relativistic phase axioms.

For a version with spectral support detection nonvacuous below the cap, append an independent physical family whose measured spectrum is in the unfolded cone and detects its chosen phase. The one additional positive measure above still satisfies the stated folded constraint. A stronger identification requiring the individual aliased measure to be a prescribed local Lorentz-covariant spectral measure would require a separate argument. The counterexample addresses positivity and the stated directional analytic estimates.

For the final rank argument with only coarse matching, after removing these aliases the relevant compact energy tests on small momentum boxes can be transferred to grid points by using the original periodic profiles. Their limits are continuous and represent the same moments in the fine variables by smooth spatial testing as in center-momentum.tex. A polynomial minorant with a strict negative margin away from the intended interval then transfers the needed Fourier signs from the periodic profiles to the common pure surrogate by the normalized \(\ell^1\) estimate. All coefficients and the finite list of tests are chosen before the late-regulator threshold. This uses no extrapolation through the coordinate planes.

## Checks

Run python3 -B work/wilson-resume/alias_root_check.py at SHA-256 eb039f37531f6b5b2601bda61755365664e24f5de7224638b04f54c5c2862f16. Exact rational arithmetic checked 8,192 momentum values with 182 low aliases, the two boundary inequalities for the full affected intervals, and 2,040 positive-residue decompositions. A floating-point probe of the barrier identity gives \(1-(4/\pi)\arcsin(1/7)=0.817484206628\) to twelve decimals. No Wilson law or actual measured cutoff coupling was used in those finite tests.
