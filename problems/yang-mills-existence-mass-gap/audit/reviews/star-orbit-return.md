# Uniform local energy and the star event on a graph

I verified work/channel14/charged-star.md SHA-256 06416ad307e582fb74f5ec1b357eb1e092c7075fbd8ff8501cebd438d5fd7072 via Stack+ packet ee2b24506a61dd01ab9da26bb7b8f1e799d2a929e1d2d96475b18e49d264875a in the workspace. The local-energy and path-event comparisons pass. The cleanest statement assumes every deleted interaction is nonnegative. If only the full V is nonnegative, the deleted sum is bounded below by \(-D'\). Then allow an additive \(D'\) in the lower energy comparison and a factor \(\exp(D')\) in the path estimate. The uniform conclusion survives. For disconnected graphs the argument uses a single nontrivial isotypic component at one vertex and does not need connections between components.

## Reduction and the energy comparison

Write s for the vertex to be deleted, N for its distinct remaining neighbors and E for the edges touching it, with loops counted only once as variables. For a normalized smooth near minimizer f of the remaining \(Q_*\) define
\[
 h(p,U)^2=\int |f(p-z,U)|^2 \gamma_N(z)\,dz,
\]
with fixed unit-variance Gaussian shifts in the p coordinates of N and no other shifts. All remaining \(X_e\) commute with these shifts since their coefficients depend only on the group variables. The length-gradient inequality applied to the vector \(f(p-z,U)\) in \(L^2(\gamma_N)\) bounds each kinetic square of h by the averaged kinetic square. The mass is unchanged, V is unaffected, and the p potential rises by at most \(|N|\dim G/2\). At a neighbor w, differentiating the Gaussian instead gives
\[
   \int |\partial_{p_w}h|^2
       \le \tfrac14\int |z_w|^2\gamma_N(z)\,dz
       =\dim G/4
\]
by Cauchy–Schwarz against the conditional densities. These arguments can use the regularized norm or an initially added strictly positive Gaussian density at arbitrarily small relative weight. In the latter case all reduced variables may be cut off at the end by smooth large p cutoffs. The approximation error can depend on the finite graph because the limit is taken before quoting the uniform comparison.

Multiply h by a fixed normalized Gaussian in \(p_s\), independent of the group variables of E. The new derivatives \(Y_{eb}\) vanish on this trial. A nonloop \(B_{eb}\) sees \(p_s\) and just one smoothed neighbor, with unit orthogonal transport. For a loop it sees the same \(p_s\) twice at cost at most four times the squared derivative norm. The sum over E is bounded by a constant depending only on the degree and the bracket metric. Added potential terms cost at most \(D'\) by the incident supremum bound. Thus \(E_0\le E_{\rm red}+C(G,D,D')\), including when isolated vertices remain and \(E_{\rm red}\) is only an infimum. The reverse lower estimate follows by dropping the kinetic squares on E and applying the reduced infimum at every fixed value of the removed variables. This gives
\[
  \tfrac12\||p_s|u\|^2\le Q_*(u)-E_0\|u\|^2+C\|u\|^2
\]
with the stated signed-summand adjustment. The estimate can be used at each neighbor separately with the same constant.

## Uniform control of the path event

Take a unit test with form excess at most \(\eta\le1\). The modulus and \(h_t=e^{-t(H_*-E_0)}|f|\) have norm at most one and excess at most \(\eta\), by the real length-gradient inequality and spectral calculus. The last estimate bounds \(\||p_w|h_t\|\) uniformly in \(t\in[0,1]\) for all needed w. Therefore the initial restriction costs \(C/R\) in the ground-normalized bilinear heat expectation. For the integrated restrictions first truncate \(|p_w|^2\); insert it between the two semigroups and integrate in t. Cauchy–Schwarz and then monotone convergence bound each integral by a fixed C, so the omitted weight is at most \(C/R^2\) per vertex. No stationary one-site marginal is assumed.

For the large increments one needs a uniform norm bound after conditioning, including arbitrarily large exterior translations. Realize each star edge with its own independent standard Lie-algebra Brownian driver \(W_e\) and let \(B_e(t)\) solve the left multiplication equation starting at identity. With the conventions of the packet the corresponding variables starting at \(a=U_e(0)\) are
\[
 U_e(t)=B_e(t)a,\quad
 \Delta_l(t)=-W_e(t),\quad
 \Delta_r(t)=\operatorname{Ad}(a^{-1})
                    \int_0^t\operatorname{Ad}(B_e(s)^{-1})\,dW_e(s).
\]
There is no Stratonovich correction in this last integral because the differentiated generator commutes with itself. A loop uses both increments at the same vertex. The bound on the two separate suprema is independent of a for each fixed driver because the adjoint action is isometric. The tail of their maximum tends to zero uniformly. These flows are triangular, preserving product Haar and Lebesgue at each fixed time. In particular the map of the deleted initial coordinates
\[
   (a_e,p_s)_E\longmapsto
     \big((B_e(1)a_e)_E,p_s+\Delta_s(1;a)\big)
\]
has that property even though its translation can depend on the initial group coordinates.

Fix these drivers and the removed initial variables. Discard the initial-vertex potential and the interactions touching E, at most incurring the signed-summand factor. On the exterior, only the remaining p potentials are translated by time-dependent amounts determined by these fixed data. For a step function of time these are generators conjugate by constant p translations to the reduced generator on each subinterval, because the remaining kinetic fields commute with translations. Each semigroup therefore has norm at most \(\exp(-t E_{\rm red})\) on its subinterval. The product has norm at most \(\exp(-E_{\rm red})\) regardless of the sizes of those translations; the extra terminal translation is unitary. For continuous shifts approximate uniformly by step functions for the fixed path. On bounded compactly supported test functions dominated convergence in the exterior Feynman–Kac integral applies by nonnegativity of the quadratic potential and boundedness below of the retained interaction. Extend the uniform operator bound by density. Finally Cauchy–Schwarz in the removed variables uses the volume-preserving terminal map displayed above. Integrate over the bad driver event, which is independent of the removed initial values. The normalized bound is \(\exp(C)\) times the unweighted tail by the local energy comparison. This also explains why taking a supremum separately over translations inside a spectral bound on the original full graph would be unnecessary.

## Local endpoint comparison

The bracket calculation for independent endpoints gives \([X_b,X_c]+X_{[b,c]}\) vertical with components \((-z,-\operatorname{Ad}(U^{-1})z)\) under the stated left multiplication convention and \(z=[e_b,e_c]\). Its next bracket with \(X_d\) separates the right endpoint. Perfectness gives the full two-endpoint vertical span. Summing endpoint coordinates for a loop preserves the needed spanning property.

Given a smooth strictly positive one-edge density, the extra restriction to paths with bounded increments retains a uniform lower bound for endpoints in a compact set. The unrestricted half-time kernel has finite *global* supremum, since by symmetry and the semigroup law it is bounded by the geometric mean of its diagonal values and the latter are independent of the starting additive coordinates and bounded on compact G. Paths that exit a large additive box in the first half cost at most that supremum times the exit probability. Use reversal for the second half, allowing a bounded change in the radius due to the compact endpoint set. Both bounds tend to zero uniformly by the Brownian representation. Subtract from the compact positive minimum of the time-one kernel.

On a good star path the exterior p trajectory with the star increments removed has bounded integrated square at every neighbor. The new terminal group elements and all independent additive endpoints formed by the gauge and one correcting translation stay in a fixed compact set. In the case of a loop absorb \(\operatorname{Ad}(g)p_s(0)-p_s(0)\) into just one of its two separate increments. This is a volume-preserving affine transformation at fixed initial data. Larger bounded replacement paths therefore have a uniform lower bound on the affected weight, including all neighboring potentials, and the remaining exterior weight cancels. This gives the asserted positive-kernel domination after integration over the vertex gauge. Taking R fixed and sufficiently large, the lower bound on the normalized good bilinear expectation can be written unambiguously as \(1/(2\mathrm e)\). The contradiction for small excess is uniform in the number of vertices and the nontrivial representation. It concerns only the charged restrictions in the specified graph Hamiltonian.

Run python3 -IB work/wilson-resume/star_orbit_check.py SHA-256 662be1e30ae049c78e6c0d6ec4d5747c76312e03d503f1595e54b1cba636b7f3. The rational finite models check 45 strict Fisher contractions, 22,500 loop endpoint transformations with 9,000 failures after omitting the additive correction, and 3,900 time-dependent translated norm products. The tests do not verify stochastic regularity or identify an uncharged mass threshold.
