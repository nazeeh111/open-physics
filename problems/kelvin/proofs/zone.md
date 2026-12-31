# A conditional comparison throughout the outer frequency region

Let Q_k, M and E be the Jacobi form, the mass and the untwisted gradient energy in continuum.md. Physical speeds have periodic part w and phase exp(i k·x). The unnormalized outward flux on a marked chamber lift uses the exponential centered at that chamber's site. Denote the vector of those eight fluxes by C_k. The letter q denotes reduced frequency, k=πq/2. We count each film once. This note and directions.md use the assumptions in double.md, acoustic.md and the geometry of axis.md Section 2, as further specified in directions.md. In particular all bounds referring to the true cluster depend on external geometry estimates.

**Outer comparison.** For all compatible H¹ speeds and all q in the reduced cube [−1,1]³ with |q|≥.9,

    Q_k(w) + .58 ||C_k w||² ≥ .21 M(w).                                 (Z)

The estimate on the entire space, including its explicit penalty outside the volume kernel, matters for the argument at smaller frequencies.

## 1. Use only three shared moments

A corner test cannot by itself control short waves between corners. A new reduction makes it feasible to test arbitrary phases. Start with the improved comparison in double.md, reserving .00002 of the reference gradient as in axis.md. Take finite flux price 1/2. Fix a mass shift λ in [0,.480]. Add eight auxiliary pressures with pressure block −2I. The coupling is the unnormalized approximate chamber flux. For complex speeds frequencies act on the two incidences independently with the signs and period shifts of the marked chamber lifts.

For each of the three representative quadrilaterals keep the pressure difference as one external variable. First eliminate the 1,160 interior trace variables, retaining 20 traces per side. Next, resolve each list of twenty by three mutually orthogonal vectors of values of polynomials of orders 0,1,2, and seventeen consecutive third differences. With segment number a from 0 through 19 the retained columns have entries

    1,       (2a−19)/20,       [(2a−19)²−133]/200 .

Here the moment basis uses the segment **index**. Uniform physical spacing is unnecessary. The third differences vanish on each polynomial and are independent by their starting positions. Reversal changes just the sign of the linear column. Keep agreement at artificial joins and the signed triple trace law only for the three corresponding coefficients. Every original field satisfies these equations. The seventeen unspecified coordinates per side may now vary independently on the two or three incidences.

The 68 released directions on each quadrilateral have strictly positive interior block by protected elimination. Minimize over them. This leaves a local matrix on twelve moments and the pressure difference. Releasing coordinates is a relaxation of the trace constraint. It can only worsen the lower bound. To see the assertion for the indefinite pressure pencil as well, view the original augmented pencil as a restriction of the augmented pencil on this larger linear space. Its nonpositive index cannot increase upon restriction.

We only perform the two local eliminations at shifts 0 and .480. On the original enlarged variables before elimination the form is affine in λ. Each endpoint is bounded below by its retained matrix acting on the external variables alone. Interpolating those **lower matrices** therefore works for every intermediate shift. The positive eliminated directions supply a strict positive form on the kernel of the restriction to retained variables. Consequently a nonpositive subspace projects injectively and the index bound transfers. This argument is also the concavity of the minimum of affine functions. All conditional gradient, density and trace error estimates were applied before relaxing any matching conditions.

## 2. Period phases and the finite matrix

Use edge anchors and the signed trace convention of double.md. There are 72 artificial joins and 112 triple sides. A trace block now has length three. At an ordinary side use one block. At a triple use the two columns (1,1,0), (0,1,1) on the three increasingly ordered pairs. These span x₁−x₂+x₃=0. With the eight pressures the dimension is

    3(72+2·112)+8 = 896.

At a node q=n/8 with integer components, the phase for a block displacement h is exp(iπ n·h/8). In grid.py each retained coordinate on an incident chart is a signed sum of coefficients times such phases. Trace displacements use the side anchor. Both pressure displacements use the indicated incident site lifted relative to the chart anchor. Changing the origin in an entire flux row is harmless because the pressure basis can be rephased unitarily. For the Hermitian form, coefficients on the two sides of a matrix entry therefore give the phase at the **difference** of the two displacements. The diagonal contribution at any coordinate includes every pair of contributions to that coordinate, even when it receives two separate pressures or traces.

For clarity, the arithmetic inequalities are as follows.

1. Work at matrix scale 2⁴⁵. The triangular comparison and first condensation use double.py and pivots.cpp as in double.md. A congruence by the rational columns above is rounded down entrywise and reduced by 81 diagonal units. The row-sum error bound justifies the matrix inequality. A second protected elimination gives three 13 by 13 matrices at each mass endpoint.
2. For the 16th roots of unity use denominator 2⁶⁰. Integer square roots enclose the first-quadrant sine and cosine using √2 and √(2±√2)/2. Each real and imaginary part has absolute error below two units at that denominator. Signs and quarter turns give the rest. Interpolate between the two retained matrices and multiply the integer coefficients by those phases. The check on the absolute coefficient in grid.py bounds the effect of phase approximation by one unit at matrix scale. Flooring the real and imaginary parts adds less than one more unit each. Subtract two diagonal units per diagonal contribution. Ignore the imaginary part on that diagonal, whose exact sum is zero. Subtract three diagonal units at both ends for every off-diagonal contribution, since 2√2<3. This is a lower Hermitian matrix by the absolute row-sum bound.
3. In hermitian.cpp remove a nonzero real diagonal p. An update multiplies the entry into the pivot by the entry out of it, dividing each real and imaginary component by p. The floating proposal is checked against signed 128-bit products and corrected to the exact quotient truncated toward zero. The resulting entrywise error is less than two in complex modulus. Subtract twice the number of remaining nonzero neighbors from their diagonals. This minorizes the Schur complement for either sign of p. Previously checked entry magnitudes below 2⁶⁰ suffice for the products, sums, residuals and ordinary signed updates. An unsafe or zero pivot stops verification. The sign counts bound the nonpositive index from above. Known Hermitian test pencils include a zero eigenvalue, which must be counted in this upper bound.

## 3. Node inequalities

Let N=|n|². At every retained node use

    λ = min(.450, .030 floor((N−30)/2)).

The nodes and their reductions under signed permutations are specified in the next section. At all 129 representatives the resulting nonpositive index is at most eight. The eight auxiliary pressures account for it by completing their negative squares. The reduced form with finite flux penalty is positive after the mass shift. The larger trace space justifies its use on all interpolants of true admissible fields.

The argument of axis.md Section 1 transfers the endpoint result to true fields with nonzero fluxes. In the notation there take K=.001, f=.5, p=.58 and d=.035. The comparison checks Γ<11 and D<.0085 from the triangle sums in double.md. In particular the flux error has mass coefficient below (1+j)·.093+(10/3)j. The weighted square estimate, after subtracting the cost of the interpolation residual, leaves the comparison mass coefficient

    λ/(1+2λK)−d−e_m .

The gradient reserve absorbs e_g. If the last coefficient is negative, convert it by division by 1−j, otherwise by 1+j. In both cases the lower coefficient is at least λ−.037 by grid.py, since λ≤.480 and the magnitude before division is below one. This yields the advertised penalized form with lower bound (λ−.037)M at every node. Only the local enclosure and material prerequisites of Jeong's comparison are used. The linear algebra is separate.

## 4. Whole boxes, including irrational frequencies

Use the mass-normalized field at one frequency also at neighboring frequencies by keeping its periodic factor fixed. On a line of physical frequencies in a coordinate direction, half the second derivative of Q is at most M. For the same derivative of a squared chamber flux, write x for that site-centered coordinate and absorb the phase into the outward test speed. The resulting quadratic form on its chamber boundary is represented by the operator

    x ⊗ x − (1 ⊗ x² + x² ⊗ 1)/2 ,

where the tensor is the outer product in surface L². Every marked cell is symmetric under a transformation that reverses this coordinate. For a barrel's axial coordinate use the isometry that also swaps its transverse axes. The centered first and third moments vanish. Thus the two displayed terms act on orthogonal subspaces. The first has norm m₂≤1 by axis.md (2). On the span of 1,x² the largest positive contribution is at most (√(m₀m₄)−m₂)/2. Since m₀≤6 and m₄≤1.02² m₂, this is at most 6·1.02²/8<1 by completing the square. Each interface is counted on two cells. The flux contribution is therefore bounded above by 2M. These differentiations are legitimate since the lifted coordinates are bounded.

Half the second derivative of the penalized form per unit **local grid coordinate** is consequently at most

    (1+2·.58)(π/2)²/8² < .084

for a unit-mass field. If g''≤2b on [0,1], subtract bt² to see that g(t) is bounded below by linear interpolation of its endpoints minus bt(1−t). Applying this one coordinate at a time gives the trilinear interpolation of the eight node bounds minus .084 Σ t_j(1−t_j).

It suffices by signed permutations to check cubes with ordered lower grid corner i satisfying 0≤i₁≤i₂≤i₃≤7 and |i+(1,1,1)|²≥.81·64. The entire cubes, including portions where a coordinate ordering changes, are used. Their 84 lower corners have 129 distinct node representatives after sorting node coordinates. This set is reconstructed and checked exactly. On a dyadic subbox in a cube the trilinear part is at least its smallest vertex value. Subtract the sum of the three maxima of the scalar quadratic errors on the respective intervals. If the maximal norm in the subbox is strictly below .9 the box can instead be omitted. Otherwise subdivide until the certified coefficient is at least .21. The finite tree in grid_boxes.py terminates after 6,566 leaves with largest local denominator 32. All calculations here use integers. This establishes (Z) on the closed outer region.

## Reproduction

Run `python3 -B proofs/grid.py` and `python3 -B proofs/grid_boxes.py`. The former compiles two short-lived C++17 programs which require signed 128-bit multiplication. Both use checked integer divisions. The latter uses only Python. The source and integer transcripts are in the project. The enclosure assumptions and their connection to the analytic form require mathematical review.

