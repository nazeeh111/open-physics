# Tensor nuclearity, ranks and Schatten estimates

Stack+ packet abe75214e80e5f86914b0da2b05d40e0a2be5d128d59edd41e720c8075d3530e verified at tensor-nuclearity.md SHA-256 c336238de33a373d4595a7dec2f8679b05e44a8d7e6f3a029ad5883391f30ba3. Sections 3–5 pass on the stated inputs. I checked the spatial cut ranks, upper and lower Schatten comparisons, leading coefficient and order of choices. The transfer of continuous operator sections and the projective norm duality are separate questions.

## Ranks

For fixed $t,v_0>0$ with $v_0<t/2$ the normalized heat trace of the spatial transfer has
\[
 \log W_x(v_0)\le v_0 t Q^2
       [p(v_0)-p(P)+\Phi_P(P)/P].
\]
This uses $p(\infty,t,Q,Q)\ge p(\infty,P,P,P)$ for $P$ sufficiently large, and monotonicity in the other side lengths. It gives $O_{t,v_0}(R^2)$ by the fixed-side pressure bound. Exponential truncation of an empty spatial gap of size $\delta R$ at $E=K B/R$ costs $\exp(-c_\delta K B+O_t(R^2))$ in trace norm. Reflection of the marked spatial layer and ordinary time Hölder bound its normalized Hilbert–Schmidt norm by the square root of another such spatial trace. Recovering the unnormalized time tensor multiplies the bound by $W_Q(t)$, logarithm $O_t(V)$. The two spatial rank factors give $\log r_0=O_{t,v_0,\delta,K}(R^2+B/R)=o(B)$ uniformly for $B\ge V$. The error constant $K$ is fixed before increasing $R$ and may pay any specified multiple of $B$. In particular $\log(D^8)\le8B$ pays the conversion from entrywise to Hilbert–Schmidt norm. Counts use the two time coefficients at each of the eight spatial points as one paired index.

The maximum determinant interpolation can be carried out on the finite coefficient lists themselves. It requires only rank across each partition, regardless of whether the cutoff choices were linear. Folding three times across the complements gives a common support in the distinguished pair of dimension $\le r_0^3$ with coefficient error multiplied by at most $(1+r_0)^3$. Orthogonal projection in the paired matrix Hilbert space gives no larger Hilbert error. Repeat for each distinguished pair and project on the tensor product of those supports. The projections commute. The product of the eight dimensions is still $\exp(o(B))$.

For the earlier heat times use an operator-norm Auerbach basis of each matrix support. A product of unit dual functionals on these spaces is bounded on the full tensor by its product-tested norm, since each Hahn–Banach extension has trace norm at most one and decomposes into rank-one functionals whose coefficient absolute values sum to at most one. This controls the coefficients on the approximating tensor by $W_Q(t')$ plus the negligible error. The sum of absolute coefficients bounds the operator norm, with no power of $D$. A bound by the product tests alone without the spatial rank input fails already for an entangled rank-one projector.

## Schatten powers

Under the Hilbert–Schmidt pairing, right multiplication by a positive heat power is positive and commutes with positive left multiplication. The resulting eigenvalues are all products of the two heat spectra, with multiplicities. The squared half factors at $h'$ and $L'/2$ give the time gaps $2\beta-2h'$ and $L-L'$. For their product operator $A$ and the column map $G$ the singular value inequality gives $s_j(G^*AG)\le\|G\|^2s_j(A)$, valid for each $j$. Raising to any positive $p$ and summing therefore gives the proposed upper estimate without using a triangle inequality for Schatten powers below one.

For the lower estimate, compressing the paired supports to $E$ and its designated conjugates does not increase their dimensions. The trace-norm Auerbach decomposition gives coefficient bounds by $\|N_E\|_1$ since the extended product of the dual operators has operator norm at most one. The eighth moment bound follows from the singular expansion of one factor, convexity, Cauchy–Schwarz and the sphere moment $8!/[d(d+1)\cdots(d+7)]$ for one coordinate squared. Hölder uses exactly eight slots and tolerates the same underlying unit vector throughout. This yields (a) after using $\|N_E\|_1\le \operatorname{Tr}M_E+d^8\|M-N\|$. The prescribed absolute error is sufficiently small since $B\ge|\log\tau|$. For (b) discard large input singular vectors in every basis element and their conjugates where appropriate. The intersection has codimension at most $d/2$ even when the individual cuts are nonintegral. The projected operator norm is then bounded by the coefficient sum times $(2k/d)^8$ plus the error, giving the claimed $\exp(o(B))u_E$.

The finite chain of compressions requires no monotonicity of normalized $u_E$. The sum of successive logarithmic ratios telescopes and the final value has a lower bound for every nonzero $E$. The unnormalized trace power can only decrease on compression by eigenvalue interlacing. Its lower bound by the ordinary trace times $\|\cdot\|^{p-1}$ uses the decreasing power on positive eigenvalues including the appropriate zero-eigenvalue convention. Combining gives the coefficient 8 of $\log D$ and $16p$ of $|\log\tau|$ before the arbitrarily small losses. At fixed $p<1/2$ the resulting power of $\tau^{-1}$ is less than one, as needed for integrability near zero.

## Parameters

The coefficient of $\Phi(v)$ is one before division by eight. One may take the activation sequence to realize $\Phi(\beta)$ and interpolate from a fixed smaller positive time to replace $v$ by $\beta$ in the final limit. The residual upper profile on this same sequence has limit at most $\Phi(\beta)$ by monotonicity. At fixed lengths the rank estimates are uniform in finite input lists. First take the volume limit with all smaller heat times and the finite compression count fixed. The two residual times may tend to infinity afterward. The eight spatial copies cover volume $Q^3=8(1+\epsilon+o(1))^3(2R)^3$, so division by eight cancels in the stated limit.

## Finite checks

Run python3 -I -B work/wilson-resume/tensor_ranks_check.py, SHA-256 01c3411c29ff10dbddbd9ac3dbd87dc1393ed9efea66f02be444be6b0c6e4e0b. The independent checks detect 17 failures of the shortcut using only the product norm. They cover 531 heat Gram bounds at the half-power endpoint, 2,880 sphere moment bounds and 544 simultaneous trimming tests. The analytic proof, not the endpoint tests, handles arbitrary real powers below the endpoint.
