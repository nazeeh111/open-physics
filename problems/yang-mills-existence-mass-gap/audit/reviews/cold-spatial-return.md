# Matching bridge and the long-link input

I verified root Stack+ packet 7d2ab137309590544ccc8ab31a614e38faa3f75414bd5ea123afb0cff1724623 against work/channel14/cold-bridge.md SHA-256 b4c2018223f762920dec757ac32c872a82b783838a4743c8e805ad194dca880e. Sections 4–5 pass given the pointwise lower bound of Sections 1–3. I checked the use of that lower bound at the constructed background and the signs for arbitrary excited eigenfunctions. This review does not replace a proof of the Gaussian normalization in Sections 1–3.

## Endpoint property

The exact required result is in work/dynamics-resume/long-seam.md, Stack+ 97bf9ffdcff0e39920fe19f4095ef29c6a3e5f111ab65e07924aac2db246f858, for the paper Long transports on open Wilson slabs. Use $W=\lfloor\sqrt\beta R\rfloor$, $H\ge C\beta$ and $1\le R\le C\beta^{1/8}$. With $Q$ the largest dyadic at most $\sqrt{\beta W}$, the failed W-step projected kernel has operator norm at most $\exp(-c H^2 R W/Q^3)$ for large $\beta$, in particular at most $1/4$. The definition of failure may require an endpoint satisfying (1) at some time in the middle half of the W steps. All dyadic lengths up to W are allowed, with squared cost $C\ell N\log^6(2\beta)/\beta$, so the weaker required power nine with any lower cutoff $cW\le W$ follows. This concerns independent vertex gauges on compact-coordinate layers of the same time slice. It does not impose that frames at adjacent short coordinates agree. The actual mixed differences are estimated after those choices. The good set is invariant and Borel by the finite minimum of the continuous weighted sums on compact gauge groups.

## Path from a good endpoint

Gauge projection makes both external arrays independently transformable without changing the kernel. The identity-time step from T to identity at fixed short links costs at most $C N L^k/\beta$, $L=\log(2\beta)$, by telescoping transverse faces and by the unit mixed differences plus the two tangential discrepancies. Both end arrays obey this order. For compact-direction U, dyadic shifts control any integer shift h up to $m+1$, since the sum of square roots of distinct powers of two below h is at most $C\sqrt h$. Combining coordinates by the triangle inequality gives the same bound for displacement bounded by h in the two spatial axes.

Let $A_t$ denote the average on the square of side $t+1$. Its first transverse difference is the mean over the remaining axis of the endpoint differences of length $t+1$, divided by $t+1$. The time increment is
\[
 A_{t+1}-A_t=\frac{2t+3}{(t+2)^2}
                    \big(\mathrm{average\ on\ new\ rim}-A_t\big).
\]
Every pair in the parentheses lies within the permitted shift range in either axis. Thus both spatial and temporal squared sums are bounded by $C N L^k/((t+1)\beta)$, including the final spatial bound. Here $m=\lfloor cW/4\rfloor$ and the few bounded exceptional values of W are absent once $\beta$ is large.

For the projection one may use polar isometry on the first $q-1$ columns followed by determinant completion, in place of thin QR if helpful. The elementary inequality
\[
       |\Phi(A)-\Phi(B)|\le C |A-B|/\sigma_{\min}(A)
\]
for full-rank first blocks follows by pairing the two polar identities and using the alternating minors for the final column. A perturbation Z uniform on a fixed small product of balls of columns has bounded density and bounded support. Conditional on the other columns, proximity to the span costs at most $C\delta^4$ in the remaining column by complex codimension at least two. For a general bounded joint density on a fixed bounded set one can instead integrate the volume bound on that column before the others. Hence the inverse second moment is finite uniformly in the unperturbed averages, and applying the above pointwise inequality at the two perturbed inputs with the same Z gives the squared difference bound directly. Thin QR also works by the stated differentiable argument. In either case the restriction $U\mapsto\Phi(U+Z)$ on $\mathrm{SU}(q)$ is uniformly close to identity in $C^1$. It is a local diffeomorphism and a degree-one covering by the isotopy through $tZ$, hence a diffeomorphism with uniformly Lipschitz inverse. Composition with this inverse fixes the prescribed group inputs exactly. An average of the two normalized nonnegative totals, the entire sum and the last spatial sum, permits a common choice satisfying both targets.

For a regular element of $\mathrm{SU}(q)$ there is one set of angle representatives of sum zero and spread less than $2\pi$. Start with one interval of length $2\pi$ containing the distinct angles. Moving the cut across one eigenvalue changes the sum by exactly $2\pi$ and translating all angles by a common period changes it by $2\pi q$. Thus the required branch exists uniquely. The inverse differential is bounded by a constant times the reciprocal smallest eigenvalue chord separation by diagonalization of the adjoint action. Under Haar the Weyl density has the squared Vandermonde, so the union of all pair-gap events at width $\delta$ has probability $O(\delta^3)$, including $\mathrm{SU}(2)$. Eigenvalues of unitary matrices can be matched continuously along a path with speed bounded in the ambient metric, for instance by the normal-matrix spectral variation bound at each step. The net argument therefore excludes a collision on any prescribed translated geodesic almost surely. Integration of the derivative squared and Fubini prove the stated bound on $L(x)-L(y)$. A single A works for the two endpoints because one averages the sum of their costs.

The prefix calculation is exact:
\[
     \prod_{j<r}W_j(x,t)=
           \exp\!\left(\frac{rtL(x)}{mR}\right) Q_r(x).
\]
At $r=R$ and $t=m$ this is A. The sum of temporal mixed errors is $C N/(mR^2)$ from the bounded logarithm and the time increment $1/(mR)$. For a transverse edge the variation of a conjugated exponential costs at most $C R^{-1}(|\Delta L|+|\Delta Q_r|)$, because the exponential is itself $O(1/R)$ from identity. Summing the squared differences in r uses $\sum_r|\Delta Q_r|^2\le R^2\sum_r|\Delta V_r|^2$ and, over all edges, $\sum|\Delta L|^2\le C R\sum|\Delta V_r|^2$. This proves the cost per slice in the second stage. In the last prefix gauge, the endpoint transverse array differs from identity by the differences of the above prefix matrices. Its total squared cost is bounded by
\[
             C\sum_{r,x\sim y}|\Delta Q_r|^2+
                   C R\sum_{x\sim y}|\Delta L|^2
        \le C R^2\sum_{r,x\sim y}|\Delta V_r|^2.
\]
The time links for the final step can realize this gauge change, then the remaining tangential difference is paid once. This includes $R=1$ and requires no choice of a continuous global winding logarithm.

The combined number of steps can be fixed in advance and is comparable to W for the two paths concatenated through the common configuration. Multiplying by $\beta$ gives the stated bound because
\[
 \frac{\beta}{m R^2}\asymp\frac{\sqrt\beta}{R^3},
 \qquad \frac{\sqrt\beta}{R^3}\gtrsim \beta^{1/8}.
\]
The prescribed logarithmic losses and $N\log\beta$ endpoint factors fit the target. This yields the lower kernel comparison of the proposed order for all good pairs, conditional on the pointwise Gaussian comparison.

## All eigenfunctions

For a nonnegative normalized v with $\langle v,Pv\rangle\ge1-\tau$ the spectrum in $[0,1]$ gives $\|P^jv-v\|^2\le j\tau$ and $\langle v,P^W v\rangle\ge1-W\tau$. Replacing the integrand on every successful path by the sum of its good-slice indicators gives
\[
  1-W\tau-\tfrac14
     \le\sum_{j=1}^{W-1}\langle P^jv,Q P^{W-j}v\rangle
     \le W\|Qv\|^2+2W\sqrt{W\tau}.
\]
No independence of the marks is used. For $\tau\le c/W^3$ the claimed lower bound on $\|Qv\|^2$ follows. The $P v$ sup estimate uses $z_\beta\gtrsim\beta^{-\dim G/2}$ to power $3N$, $0\le e^{-\beta V/2}\le1$ and $\|A\|\ge e^{-C N}$ from the pressure theorem. The small loss $\sqrt\tau$ between $\langle Qv,Pv\rangle$ and $\|Qv\|^2$ gives $\int Qv\ge e^{-C N\log\beta}/(8W)$.

For a real eigenfunction $f=a_+v_+-a_-v_-$ orthogonal to the strictly positive vacuum, both coefficients are positive. Pair the eigen-equation with each signed part separately. Positivity of the kernel implies each $\langle v_\pm,Pv_\pm\rangle\ge\lambda$, so the preceding estimate applies separately to both. One of $a_+/a_-$ and its reciprocal is at least one, which suffices in the power-n identity using the lower bound on the cross term. The norm of $P^n$ is one. Since $1-\lambda^n\le n(1-\lambda)$ and $\log n,\log W,N\log\beta$ fit in $C M\sqrt\beta/R^2$, the asserted lower bound follows. A real eigenfunction exists at the top of the nontrivial spectrum if it is positive, by compactness and preservation of real functions. The null spectrum poses no problem. This argument controls every sector of the unmodified finite operator. It does not bound the spectrum of a selected phase after cutoff removal.

The exact control work/dynamics-resume/cold_support_check.py SHA-256 ae20509842fcb730f70a9c65fd72bd0171a0d65000493478b0873a1c01a7c0aa checks 5,456 short-direction quaternion prefix identities with 2,040 conjugation omissions detected, 23 square-average and rim identities, 1,296 normalized sign comparisons, 384 Wilson scale substitutions, and 18,495 disk character commutators with 13,404 reversed-phase failures. The same finite controls are used in the center pairing reviews.
