# A second area calculation

The calculation starts from the degree-six data and one rational scalar. It imports neither the primary verifier nor its transcripts. It reconstructs the topology with **unweighted** bisectors, indexes seams by the incident sites, converts every patch to Cartesian power polynomials by finite differences, and integrates an algebraic function using a positive rational rule with a power-series error bound.

```sh
python3 -B checks/box_quadrature.py
python3 -B checks/area_independent.py
```

The [second output](../results/area-independent.txt) gives the interval

    5.288338993419209395656788 ≤ S ≤ 5.288338993419209395656789.

This interval has width one unit in the twenty-fourth decimal place. It is contained in the [primary interval](../results/curved64.txt). Both use the same proposed coordinates. Independence here concerns the implementation and integration argument. Neither determines the exact area of the equilibrium.

## Geometry and volumes

Use twice physical coordinates to reconstruct an unweighted Voronoi diagram on the lift of the eight labeled sites. Within distance three of a site, enumerate all bisector triples. Their normals span with a positive dependence. All feasible vertices are simple and have distance less than 3/2. More distant sites therefore have slack. Two vertices on a given face are incident to a common edge precisely when their four-site sets have three elements in common. Orient the successive pair by the positive scalar product with the outward normal of the cross product of the two vectors from the face centroid.

Represent a control by a formal weighted set of the incident-site lists of the corners of the fan triangle. The face centroid uses its two sites and each vertex its four sites. Delete zero weights and normalize by a simultaneous period translation using the lexicographically least site of the remaining lists. This keeps all lifts consistent, including at endpoints of a seam. The 48 signed axis operations use the additional translation (2,2,2) for an odd permutation. A negative determinant reverses the order of the end vertices. Reversing the incident chamber also reverses that order. Each input orbit and its reverse must cover an as-yet unassigned set of oriented triangles, exhausting 552 in all. The formal-key test checks every transformed representative and gives 78,392 distinct controls. A reversed triangle uses exactly the same control coordinates in the common lift.

The correction at index (22,1,1) on a fan originating in a twelve-faced cell uses the rational scalar in `checks/area_independent.py` times the doubled site difference. Treat the scalar as part of the input. For each small triangle, write the patch X in ordinary coordinates u,v. Its coefficient of u^i v^j is the iterated forward difference of the controls at the origin times the trinomial coefficient of (6−i−j,i,j). Let J be the cross product of the partial derivatives. For both sides convert the cone polynomials X·J and (N/2−X)·J directly to degree-16 Bernstein form. Every coefficient exceeds 0.003897390112. Integrating both polynomials divided by three on each reference triangle gives the total volumes of the two orbits independently, 2 and 6. The symmetry and degree-one argument in [the construction proof](../proofs/witness.md) applies equally to this unweighted reference.

## Integral with an explicit remainder

On the reference triangle set u=(1+x)/2 and v=(1−x)(1+y)/4 with x,y in [−1,1]. If E denotes uniform probability on the square, area is E[(1−x)|J|/2]. Subdivide the square, using x=(c+X)/r, y=(e+Y)/r on one subrectangle of relative area 1/r². Write K for the integer polynomial vector of coefficients of J on this rectangle, with common positive denominator D. Its degree in either variable is at most ten. Put G=|K|².

Choose an integer ρ≥2 satisfying

    Σ_(i+j>0) |G_ij| ρ^(i+j) ≤ G_00.

If necessary subdivide again. This check succeeds on all 590 final rectangles. The power series of t=√G/D has weighted sum of absolute coefficients at most 2t₀ where t₀=√G₀₀/D. Indeed the weighted sum is a submultiplicative norm. The normalized polynomial (G−G₀₀)/G₀₀ has norm at most one. For the binomial square-root series the sum of absolute coefficients after the constant is one, by monotone convergence in 1−√(1−s) as s increases to one. Terms of t of total degree at least m therefore have uniform sum at most 2t₀ρ^(−m) on the square.

Propose a positive normalized rule in one variable with n nodes. Check its rational weights, nodes in [−1,1] and every moment through degree m=2n−1 against the exact uniform moment (zero in odd degree, 1/(j+1) in even degree). Each error must be at most 10^(−31). The tensor rule has moment error at most twice that by telescoping products. Multiplication by (1−x)/2 raises degree by at most one and its coefficient norm is at most one since |c|≤r−1. Hence all terms of t with degree less than m cost at most 4t₀·10^(−31) in the comparison. The tail costs at most 4t₀ρ^(−m) between two positive probability measures. No accuracy assumption about the floating-point proposal of nodes or weights enters this bound.

Finally powers of a node are rounded downward on a grid of step 1/B with B=10³⁶. Since the exact and the rounded powers lie in [−1,1], the product of two powers changes by at most 2/B. The reverse triangle inequality bounds the pointwise length error by twice the sum of absolute component coefficients of K divided by BD. Taking an integer square root after accumulating the products at scale B² costs at most 1/(DB²) more. The total interval radius on this rectangle, before the factor 1/r², is bounded by

    4t₀ (10^(−31) + ρ^(−m)) + 2Σ|K_ij|/(BD) + 1/(DB²).

The rule chooses ρ^m≥10²⁷. Add the resulting rational bounds, use the fan multiplicities and divide by four to count the two sides of every wall over eight chambers. The final rounding at 10²⁴ is outward.

## A failed short route

One could instead interpolate a nonnegative polynomial b approximating the reciprocal length. For g=t² and h=1−gb²,

    0 ≤ t − gb(1+h/2) ≤ t h².

The [Lean proof](../formal/Reciprocal.lean) checks the scalar bracket with an upper bound on t. On this example the degree-eight reciprocal and a crude coefficient bound on t gave a much wider interval of about 10^(−8). That was enough to miss the target but insufficient for a high-precision comparison. The retained function `reciprocal` records that experiment. The final calculation uses the square subdivision above.
