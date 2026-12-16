# Smooth gauge, interpolation and obstruction audit

**Finding requiring correction.** I verified packet `2db54720f664c4af4483789251b4ff38eaff6b89e1e2382219db7d746d84bc74` in `work/wilson-resume` before reviewing the manuscript with SHA-256 `98a26c117ba9449fd8518df7af8eddc698958bb83572f625dc2a73a9743614df`. Sections 1–3 and 9 pass subject to the index correction below. This review does not certify the determinant, comparison potential or diffusion estimates of Sections 4–8. The thermal estimate leaves open the occupation bound at fixed physical scales.

## Transport identity

In the displayed identity at line 559 the second defect factor must be $D_{jlk}$, in place of $D_{ljk}$. Indeed
\[
 \sum_l w_l D_{ilj}D_{jlk}
 = b_{ik}-b_{ij}a_{jk}-a_{ij}b_{jk}+a_{ij}a_{jk}.
\]
The middle cancellation uses $a_{lj}a_{jl}=1$. Subtracting this sum from $(b_{ij}-a_{ij})(b_{jk}-a_{jk})$ gives exactly $b_{ij}b_{jk}-b_{ik}$. No commutativity is involved. The corrected expression is the product of the factors in the prose immediately below the formula. The quadratic defect estimate and derivative argument remain valid.

## Scale and orientation checks

For integral even $t$ the nonnegative transfer kernel gives the stated square root of the joint law. The overlap of this square root with the two marginal square roots has upper bound $W(t)^{-1/2}$ and lower bound $\exp(-I/2)$ from Jensen under the joint law. Long spatial periods can be cut by reassigning wrap links to the new endpoints. Only plaquettes within one row of the cuts are affected. Thus the comparison for the partition function is uniform in the auxiliary period $s$ after division by $s$, and the limit gives the same cost for the top eigenvalue. At $m$ of order $\sqrt\beta L^{-5}$ the two logarithms cost $O(L^2)$ together, giving the stated $L^{17}$ power. With the period truncation in use there are only polynomially many coordinate rectangles. Their threshold $s\sqrt l$ costs $\exp(-cL^{3/2})$ per test by the upper half of the perimeter-tails theorem, which allows this aspect ratio and period range.

On a free box, rooting the gauge loses at most $O(m)$ converting a gradient maximum to a value maximum. The contraction coefficient is $O(mL^2\delta)=O(L^{-1/4})$ and tends to zero at the endpoint. For uniqueness of a constant rotation one uses the product of the derivative $O(L\delta+\|\phi\|_\infty)$ with $\|D_B\phi\|_\infty\le\min(CL\delta,2\|\phi\|_\infty)$, so no factor $m^2$ is required. Mean normalization by nearest projection controls the infinitesimal constant mode, since its mean times $|B|^{1/2}$ is at most $C\|\kappa-1\|_\infty\|\xi\|_2$. This yields the claimed variation estimate after pairing the differentiated divergence equation with $\xi$. In a box enlargement the dyadic frame bound applies because the necessary rectangle lengths fit inside $128m$ and every period is at least $512m$.

## Background and local gluing

The positive tree links with later coordinates zero form a spanning tree. Relative rotations on it are independent Haar under independent vertex rotations. For nonwrapping direction $i$, using the plaquette one step earlier in a positive later coordinate accesses only earlier edge data and two known higher-direction links. The analogous wrapping pattern uses increasing transverse coordinate sum. The cost beyond bounded packing choices is one free net point per direction.

The lifted neighborhoods of twelve box steps fit in a Euclidean rectangle of the coarse grid since all periods have at least 256 boxes. Products of the chosen coordinate transports around a triangle differ from identity by $O(b)$ using boundedly many plaquette moves. Extra zero-weight indices do not affect the previously computed entries. This avoids assuming a global trivialization on the torus. For the projected average the key quadratic estimate follows because each input product is on the group. Subtracting the weighted expansions of $\pi-\mathrm{id}$ at these products cancels the constant and first-order terms. Differentiating the quadratic remainders gives precisely $O(d_n t_n + d_n^2(a_*+z_n))$. Summing the two recurrences and using geometric decay of $d_n$ allows the stated absorptions. The resulting bounds on neighboring transitions give small links in the common frame. Fixing a single vertex for all weights around a plaquette costs $O(b/m^2)$ and the individual transports then telescope up to $O(b^2/m^2)$. The final approximate gauge comparison uses the same frame at both endpoints and only paths lying in the $6m$ enlargement. The adjacent weight sets have union in this region, so zero-weight terms at one end are also permitted. No independence of overlapping charts is used.

## Nonabelian checks

For the flat example the stabilizing field is covariantly constant on the full torus and of zero mean in each box. The differentiated link gauge therefore vanishes before applying the divergence. This tests the kernel directly. For a sharp curvature case take $X=i\sigma_1$, $Y=i\sigma_2$ in the defining representation of $\mathrm{SU}(2)$ with unit normalized norm. The commutator cost along the prescribed variation is exactly $2(\sin^2 a-\sin^2 z)^2$. Its second derivative at zero is $-8\sin^2 a$, in agreement with the coefficient $-2a^2|[X,Y]|^2$. Adding the two penalties gives second derivative per site $2/m^2-8\sin^2 a$, negative already at $a=1/m$ for $m\ge8$ but positive at $a=1/(4m)$ on this direction. These examples concern the scale of uniform chart estimates. They cannot establish the frequency of the violating fields under a calibrated action.

Run `python3 -B work/dynamics-resume/smooth_interpolation_audit.py` (SHA-256 `97c6c74af173dc7d7dae3b2a7aa45b7790c335d3abddfac475431348a88e77d6`). The corrected defect identity passed all 324 exact noncommuting rational $\mathrm{SO}(3)$ checks over twelve perturbation scales. The frozen version failed 72 of them. The script also checked 257 adjoint cycles, rejected their half-turn control and verified 514 signs in the explicit $\mathrm{SU}(2)$ formula.
## Resolution

I verified the linked revision packet `e63d2782f1d8208d65721d2b407f7fe3cfe7c4e37620c559390f27a0d26423d4` current, and compared the source with SHA-256 `e4f5a7223e1c542f1f5bca8bd9a4de4078864bd154f65cc11f9f07bdca14b7bc` against the frozen first version. The corrected identity uses $D_{jlk}$ and the explicit quaternion example agrees with the independent formula above. The other changes in scope are typographical or equivalent wording. The substantive finding is resolved. Sections 1–3 and 9 pass in the revised version.
