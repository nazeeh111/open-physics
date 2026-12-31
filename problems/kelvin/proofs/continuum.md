# A finite certification principle for a periodic Jacobi form

This is a reduction theorem. It does not certify the sign for a particular constant-mean-curvature foam. It gives a separate route to that sign which does not assume a finite element ansatz on the competitors. Its input hypotheses, especially effective enclosures for the true equilibrium, matter.

## Continuum problem

Take a three-dimensional periodic equilibrium with finitely many bounded marked chambers per cube of side two. Require a connected infinite adjacency graph on the lifted chambers. Work with complex scalar normal speeds on oriented two-sided films, one copy per film modulo periods. They are in H¹ on each film, with signed traces summing to zero at triple lines. In a fixed periodic gauge call this space X. Use the Jacobi form, with the first argument conjugate-linear,

    Q₀(v) = Σ_f ∫ ( |∇_f v|² − |A_f|² |v|² ) + Σ_{e,f} ∫ q_ef |v|².

Here ∇_f is the surface gradient, A_f is the second fundamental form and q_ef the signed edge coefficient. The conventions are those of [Jeong, Paper 3 v2, §3](https://hexagonmath.org/2612.02396v2). The result also applies when the displayed zero-order coefficients are replaced by others with the same hypotheses. Write M for the surface L² inner product. Assume the following.

* The three translation fields T a = n·a, n the oriented unit normal, belong to X and are independent. They are Jacobi fields, Q₀(Ta,w)=0 for every w∈X. For k below, the first-order part of Q_k(Ta) in k vanishes identically for every complex a. Central inversion symmetry of the surfaces ensures this last assertion, as explained below.
* For the marked chamber lifts C_b the Gauss formula holds, and their positive volumes are finite. Normal signs in chamber fluxes are outward. Face interiors admit H¹ bumps. A finite collection of bi-Lipschitz parameter triangles describes the films, with straight parameter sides, matching affine edge parameters and fixed linear trace relations, including equalities on artificial seams.

Put k in the closed cube [−π/2,π/2]³. A phase change e^{i k·x} gives every quasi-periodic speed from a periodic one, since multiplication respects all edge conditions. On X set

    Q_k(v)=Q₀(v)+L_k(v,v)+B_k(v,v),
    L_h(u,v)= i Σ_f ∫ [ (∇_f ū·h) v − ū (h·∇_f v) ],
    B_h(u,v)= Σ_f ∫ |P_f h|² ū v,

where P_f is tangential projection. Indeed the gradient becomes ∇_f+iP_f k. L_h(Ta,Ta) vanishes by inversion, since the normal flips up to face orientation while its derivative is even up to the same orientation. No assumption about real Bloch eigenvectors is made. Impose all chamber equations

    C_b(k)v = ∫_{∂C_b} e^{i k·x} v_out(x) = 0.

Here C_b denotes a chamber, and C_b(k) the indicated linear functional. Use the repeated oriented speed on the indicated lift, before multiplication by the phase. Multiplying an entire equation by a unit scalar has no effect.

## Resolve the zero frequency

Write k=rθ with |θ|=1, r≥0 and k in the cube. On r>0 write v=w+Ta/r with w in the M-orthogonal complement Y of translations in X. Define

    F(r,θ,a,w) = Q_k(w)
        + 2 Re[ L_θ(w,Ta) + r B_θ(w,Ta) ] + B_θ(Ta,Ta),
    D_b(r,θ,a,w) = C_b(k)w + i (θ·a) ∫_{C_b} e^{i k·x} dx.

These expressions are exactly Q_k(v) and C_b(k)v by the translation identities and Gauss' formula. They are continuous forms all the way to r=0. In particular the singular factor 1/r has disappeared from all coefficient bounds. Only the answer in this *rescaled* norm is tested. At r=0 the equations reduce to θ·a=0 and C_b(0)w=0, by summing over chambers; at positive r all rows are independent. To see independence, apply a putative linear relation to test functions supported inside a face. Coefficients assigned to its incident chambers must agree after multiplying them by the phases of their lifted positions (using inverse phases for translating the marked integration domains). Connectivity propagates one value, which must be invariant under every period phase. A nontrivial character forces zero. At zero the image of C(0) on X is exactly the zero-sum space by the same argument. Orthogonal projection to Y preserves this image by Gauss' formula. The missing row is supplied by θ·a. Thus D on ℂ³⊕Y is surjective everywhere, and has locally continuous uniformly bounded right inverses by compactness and inversion of finite minors.

Define m to be the infimum of F subject to D=0 over these parameters with

    |a|² + M(w,w) = 1.

If m>0, then the constrained second variation dominates m(r²|a_original|²+M(w,w)) at every positive frequency, where a_original=a/r. At Γ it dominates mM(w,w) modulo translations. Summing on the dual of any finite-index sublattice proves collective stability at second order for every period. The same bound for compactly supported tests follows by a sufficiently large period. If m<0, some finite period has a negative direction. Indeed a negative test persists under small changes of frequency after correction with the continuous right inverse, including motion away from r=0. Rational characters are dense. A real negative test follows by pairing conjugates or taking real and imaginary parts on the corresponding cover. This is a statement about the second variation. Realization by nonlinear competitors requires separate geometric regularity and volume correction. If m=0 there is no negative direction, but it remains open whether some finite cover has an extra zero mode or whether uniform control is lost only in the limit.

For the test at r=0 alone, if Q₀ is coercive on Y∩ker C(0), minimize the quadratic expression in w there. Boundedness of the cross functional and coercivity give a unique minimizing corrector by the Hilbert-space representation theorem. The resulting acoustic energy is biquadratic in θ and a, restricted to θ·a=0. One may define it on all pairs by using the same subspace before imposing this last condition. With signed-permutation symmetry it reduces on transverse real vectors in dimension three to

    b |θ|² |a|² + c Σ_j θ_j² a_j².

Indeed only the three cubic invariants in locality.md occur, and (θ·a)² vanishes. The value of Σθ_j²a_j² for unit orthogonal vectors ranges between zero and one half. Each θ_j²+a_j²≤1 by orthonormality, and 4θ_j²a_j²≤(θ_j²+a_j²)². The endpoints are attained at a coordinate pair and the two face diagonals (1,1,0),(1,−1,0) after normalization. Real and imaginary parts give the complex case. Two relaxed shears therefore test every limiting direction. This conclusion requires actual relaxed coefficients, including the work of the corrector.

## Finiteness with effective data

Here are sufficient input conditions for a terminating pair of finite tests under the promise m≠0. They avoid any claim that a fixed cutoff in wavelength or a fixed mesh settles the issue.

Use rational reference triangles and known uniform ellipticity and density bounds. In parameter coordinates let G be the real positive definite tensor in the principal term ∫∇w* G ∇w. Suppose G and G⁻¹ have computable rational step approximations in L¹ with errors, with a known uniform bound for both tensors. Assume the bulk and edge zero-order coefficients (including densities) have effective L² approximations. Require L⁴ approximations of coefficients multiplying a gradient times a value and L² approximations of coefficients multiplying a gradient alone. Assume the same or better L² data for value-linear functionals. Constants, translations and chamber phase moments occurring in the reduced problem must have effective enclosures. All coefficient approximations can be taken on common midpoint refinements, uniformly on frequency boxes, with certified errors tending to zero as boxes shrink and subdivisions increase. For frequency-dependent data this means step approximations in space and parameters or rational polynomials in parameters with the stated spatial errors. The elementary phase is uniformly approximable by Taylor polynomials on bounded lifts. Supply effective Sobolev and trace constants for L⁴ of w in the bulk and on sides and a bound

    F ≥ α Σ∫ |∇w|² − β ( M(w,w)+|a|² ),   α>0.

These are hypotheses on the input. They can be loose. An actual equilibrium supplied only as a point lying in one fixed enclosure might give usable tests, but need not meet the arbitrarily refinable data assumption.

### Lower certificates

It suffices to exclude F≤0 on the normalized set. Such a candidate has known bounds on |a|, the sum of H¹ norms squared, the L² traces and the bulk and trace L⁴ norms. Use a rational upper bound R for these bounds, enlarged to exceed one. Realify complex quantities throughout. At refinement level j retain means of w and its two weak derivatives on every small triangle and means of the traces on the subdivided original sides. Impose exact consistency on refinement, all linear trace relations, and Jensen bounds on the resulting step functions in the indicated norms. For a true w, write U_j for the step values and V_j for its step boundary values. Uniformly,

    ||U_j−w||₂ ≤ C R 2^(−j),    ||V_j−tr w||₂ ≤ C R 2^(−j/2).

The first follows from the mean Poincaré inequality on each similar triangle. For example integrate the squared difference along the segment between two points, using Jensen in the segment parameter. In the first half change the first endpoint to the segment point with Jacobian loss at most four in two dimensions, and in the second half use the second endpoint. For the trace, use the triangle average first since the side average is optimal. Apply divergence to (x−x_opposite)|w−average|². Only the chosen side contributes, with coefficient the altitude. The first estimate and Cauchy–Schwarz give the claimed rate by similarity and bounded multiplicity. This gives computable C from the reference triangles. Impose the corresponding bounds between levels j and l≥j by summing the two errors. These bounds force strong L² convergence of compatible infinite lists of step values and traces.

At stage n include the following finite tests, retaining earlier ones. Frequency parameters range over the compact direction sphere and radial interval, with outer rational approximations to the cube conditions and π tending to exactness.

1. Test integration by parts separately on each original reference triangle with the first n rational polynomial vector fields of a dense enumeration. For the derivative terms replace the field by its refined step approximation in L², with error multiplied by the gradient bound. Similarly handle values and boundary integrals. Use all earlier fields with errors tending to zero for each fixed field. This identifies weak derivatives and traces in any limiting list, by interior testing and then the trace identity. Polynomial testing suffices by C¹ approximation of smooth test functions on the closed triangle, for example by polynomial approximation on a containing rectangle after smooth extension.
2. Impose normalization, translation orthogonality and the equations D=0 with certified vanishing errors. For the lower-order terms approximate coefficients by bounded step functions with the stated error norms. Hölder's inequality controls the discarded parts by powers of R. Now approximate w and traces in those terms by their step means using the two displayed rates. For a product with a gradient use the bulk L² error times the gradient bound and the step coefficient sup norm. Make the means sufficiently fine *after* fixing the coefficient approximations. Products containing one gradient of w can then integrate that gradient exactly by its mean. For the terms quadratic in values use the sum of L² bounds times the L² error. This gives finite polynomial expressions for all lower-order terms with error tending uniformly to zero.
3. For the principal term use the lower tests

       Σ∫ ( 2 Re ψ*∇w − ψ* G⁻¹ ψ )

   for every member of an increasing finite list of rational complex vector step fields on midpoint subdivisions. Use the measured means for the linear part and certified upper bounds for the subtracted constants via the L¹ data. Require each such lower test plus the approximated remaining terms of F to be ≤ the allowance for errors. This is necessary by completing a square. Enlarge the list to exhaust a dense set in L², and refine the constant bounds for every fixed member.

The finite conditions are rational semialgebraic, using finite unions of closed parameter boxes with valid enclosures on all their boundaries. Terms from earlier tests can be retained with all their outer allowances. They are decidable by quantifier elimination over the reals. If all stages pass feasibility, take a diagonal subsequence using the fixed moment bounds at every level. The gradient lists are the conditional expectations of L² fields by weak compactness. The strong step bounds give limits w and traces. Integration by parts identifies both and places w in X. The lower-order limits are the true terms by first fixing the bounded coefficient approximations, passing to the fine means and then removing the approximations. Taking the supremum in item 3 returns the full principal energy by L² density and ellipticity. Thus there is a normalized candidate with F≤0. When m>0, some finite stage must be infeasible. A positive numerical lower margin can also be certified by dovetailing the same tests with small positive right sides and an enlarged R.

### Negative certificates

A dense conforming class is available on the reference triangles. For precision, one can take piecewise linear functions on matching midpoint meshes satisfying the edge relations and vanishing at the original vertices. Here is a justification. First cut off at the vertices by a common radial logarithmic cutoff in normalized triangle coordinates (use one minus the barycentric coordinate of the vertex as radius, so the traces match). In each dyadic annulus the contribution to the squared norm from the gradient of a cutoff changing over N annuli is at most C/N² times the annular mean square of the field. Successive annular means differ by at most a constant times the L² gradient norm on their union by scaled Poincaré, so the differences are square summable. The means are o(√j) at depth j by splitting off a fixed prefix and applying Cauchy–Schwarz to the tail. The mean square is therefore o(j)+O(1) by the same scaled Poincaré inequality within each annulus. Summing the cutoff errors gives o(1), taking for instance depths N to 2N. The removed H¹ mass tends to zero. Away from the tips use a partition into side collars and interiors, with matching scalar cutoffs across each side. In the common collar coordinates reflect components in the trace subspace evenly and orthogonal components oddly (their trace is zero). Symmetric smoothing preserves the relations. Interior smoothing and then conforming interpolation on the reference meshes give density. Rational real and imaginary nodal values suffice for the signed linear trace rules.

Enumerate rational nonzero characters and finite combinations of these fields. At each frequency correct the finite functions in X to satisfy C(k)=0 using a list of conforming directions giving an invertible finite volume matrix. Such a list exists by density and surjectivity. Use interval bounds to certify a nonzero determinant and strict negativity after correction. All terms are computable by the input assumptions. If m<0 some finite test succeeds by the persistence argument and density. Dovetail both procedures, interleaving precision with the enumeration of tests and correction matrices so that a singular trial cannot stall the search. No termination claim at m=0 follows. Neither an evaluation of m for the smooth Weaire–Phelan foam nor a theorem of nonlinear minimality for that foam is contained in this reduction.
