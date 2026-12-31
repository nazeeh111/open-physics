# Additional open neighborhoods of nonzero phase

Assume the analytic and geometric data of double.md with the distance bound R=1.02 from acoustic.md. Let q be a reduced frequency, so the multiplier of a primitive block translation by l is exp(i π q·l). In the Euclidean balls below, distances are measured on the torus modulo 2, including signed permutations of the centers. With M the true squared L² mass, conditional lower bounds are

| Center | Radius | Lower multiple of M | Possible excluded dimensions |
| --- | ---: | ---: | ---: |
| X = (1,0,0) | 0.054 | 0.04 | 0 |
| M = (1,1,0) | 0.103 | 0.07 | 0 |
| R = (1,1,1) | 0.142 | 0.10 | 0 |
| Γ = (0,0,0) | 0.160 | 0.12 | 3 |

The row at Γ bounds the number of low modes and by itself gives no sign on those three. See acoustic.md for the separate estimate close to Γ.

## Proof

Shift a field at the query phase back to the center phase by multiplying by exp(−i h·x), with h the physical change vector and |h|≤11/7 times the radius. Traces stay compatible. Call the shifted field v. The shift leaves surface mass and edge potential unchanged. On the shifted fields use the comparison proof of double.md with 0.12 of comparison gradient E₀ reserved before minorizing the tensor. The remaining interpolation constant is k<0.0004. The four shifts λ used for the shifted penalized finite matrix are 0.21, 0.60, 1.05 and 1.30 in the order in the table. The raw pressure penalty is P=0.65. The modified counts give the excluded dimensions in the last column. This is a codimension bound on the shifted fields, still valid on a subspace defined by the true volume equations at the query phase.

Those equations involve a factor exp(i h·x). Centering the phase separately at the marking of each chamber and using |exp(i t)−1|≤|t| gives

    ||C* v|| ≤ √12 R |h| √M*(v) ≤ 3.54 |h| √M₀(v).

The first constant uses area at most six for each chamber and two incidences per film. The comparison code checks the area upper bound via J₊ and the stated relative perturbation. Thus in double.md the bound on ||C_h|| now has an added 3.54 |h| in the mass coefficient. Apply Young's inequality with τ=0.12. Let

    f=P(1+1/τ) 11k,
    d=P(1+τ)[(1+j)0.095 + (10/3)j + 3.54 |h|]².

The flux allowance is at most fℛ+dM₀. Exactly as in double.md, and reserving the gradient term, the lower bound at the center becomes

    Q*(v) ≥ 0.119 E*(v) + [λ/(1+λ k/(1−f))−d−e_m] M*(v)/(1+j).

Indeed (0.12−e_g)/(1+g_d)>0.119, and the bracket is positive throughout. Here g_d is the relative metric distortion. On undoing the phase, the gradient creates a cross term and a nonnegative square. Completing the square with 0.119 E* costs at most (1/0.119−1)|h|² M*. The rational tests in bands.py check these implications. The result extends to irrational phases without replacing a continuum of wave numbers by a finite grid.
