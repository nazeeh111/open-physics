# Earlier bounds and replay scope

This record concerns the order-three **real** Grothendieck constant, with no restriction on the size of a finite rectangular matrix. The [question](https://qiqc-op.com/problem/op_f481af11654b3f28/) and [Acín, Gisin and Toner, Theorem 1](https://arxiv.org/abs/quant-ph/0606138) fix the physical scope. The PDF derives the equivalence, including the zero marginals, and gives the new comparisons. The calculations below explain the use of prior work.

## The unrestricted Bell inequality at 173/250

The [finite test](paper/violation.pdf) uses the six odd multipliers from [Section 8 of the first paper](paper/werner.pdf), the regular polygons of [Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/) with the weights in the [symmetry paper](paper/symmetry.pdf), and the latitude identity and last 14 records from the [stationary calculation](paper/stationary.pdf). The proof uses positive quadrature as in the [IOL transfer](https://lemmata.iol.berlin/grothendieck-lower-bounds/). All numerical inputs for the violation are in the [source archive](paper/arxiv/violation.tar.gz). The earlier local model supplies the opposite end of the interval for $v_c$. The earlier dyadic search coverage described below is relevant to the earlier upper bounds on $v_c$.

A score near the target requires attention to the third angular component of the difference of the responses and the fifth component of their sum. The two components can occur together with arbitrary relative phase. The new comparison fixes these moments to within a ball, keeps arbitrary changes of the signs on the sphere, and eliminates a quadratic form on a pair of reference curves. A separate calculation prices the same moments using latitude variations at a maximizing pair.

### Replay of the new result

From the [checker directory](violation/README.md), run `python3 -ESBu verify.py`. Both methods use the same mathematical reductions and data. Their arithmetic differs.

- Two independent subdivisions verify complete coverage by the 654 records of `charts.bin`. The rectangular proof visits 15,173 nodes and the triangular proof 23,138. Both reach depth 15. Positive trigonometric interpolation, absolute tail bounds and bounds on the masses cover the intervals between grid points.
- Each arithmetic path verifies 4,565,870 rows and all 19,155,445,037 unordered interactions within the records, including diagonals. The first uses binary64 intervals and integer convolution. The second uses dyadic intervals and Fourier sums with analytic alias bounds. Both give a strict upper bound of $691999/10^6$ on the cases assigned to these records. The largest upper estimate rounded upward to a billionth was $0.691998865$ on both paths. The rounded estimates agreed in 562 regions. The proof uses the separate upper bounds, with no assumption of equal rounding.
- The latitude calculations check 2,820 and 4,104 frequency matrices, respectively, and three nonnegative quadratic-form controls on each of 30 closed intervals. The remaining sign test enumerates the polygon words twice. Both calculations control the infinite frequency tails.
- Two methods isolate the 1,024 positive Gauss heights and check all quadrature, azimuth and polynomial tables. The listed directions use exact roots. An entrywise error below 2 at scale $2^{80}$ costs at most $2^{45}$ in either total. All $2^{44}$ coefficients are covered. Direct evaluation on 57 pairs and their transposes also checked the implementation, including floor rounding of negative entries.
- The full run used Python 3.14.7 and Apple Clang 21.0.0 on arm64. The [manifest](violation/SHA256SUMS) covers 38 files. Its digest is printed in Appendix C. After a typesetting correction to the command option, all 39 ancillary files, including the manifest, were compared byte for byte with the files used for the full calculation. The direct and bundled TeX builds produced the same PDF. Every page was inspected.

Targeted tests removed part of the amplitude domain, perturbed a cosine, a Gauss weight, a band threshold and a radial price, and increased the radius of record 123 from $0.013684$ to $0.12$. These tests failed as expected, including both arithmetic paths for the altered radius. The unmodified record passed. A separate integer read of the packed records checked all tilt norms, reciprocal-product lower bounds, transform sizes and price encodings. The extra checks are diagnostics. The [paper](paper/violation.pdf) and its complete verifier give the argument.

As a symmetry test we reflected the longitudes of records 123, 315, 604 and 615. This conjugates the angular coefficients and moment pairs. A grid row at nonzero longitude index $i$ and meridian index $j$ moves to $(p-i,n-1-j)$ under the folding of Section 5.2. The rows at longitude zero stay fixed. The centre of record 615 has zero fifth harmonic, so we also exchanged parties and rotated by $\pi$, both with and without the reflection. All six transformed records passed both paths. Within each path the upper estimates rounded up to the same billionth as the original records.

A [direct calculation with the matrix tables](audits/README.md) groups terms by longitude difference and computes the first 12 powers and the constant term exactly. It recovers the vector lower bound without evaluating the taper multiplier. The all-positive sign lists have score divided by $Q$ in $(0.691988222606,0.691988222641)$. This cross-check concerns a single signing and the fixed vector strategy.

A [change of radial basis](audits/README.md) reproduced the twelve angular matrices and the hemisphere polynomial exactly. After clearing denominators, the degrees of the kernel and its two tangential derivatives in the three variables are at most $22,22,11$. All three formulas agreed on a determining grid of $23\times23\times12$ rational points. The sixty-four upper Gram matrices in each proof also agree after the change of basis to within $10^{-21}$ per entry, with separate rounding allowances. Perturbations of both extreme degrees and of the derivative normalization failed the identity check.

A [third coverage check](audits/README.md) uses the actual Cartesian centres. It chooses a single rational rotation throughout each solid in the two amplitudes and the phase. Convexity and Taylor bounds on the cosines and sines then suffice at the corners. The calculation covers 38,669 solids and excludes 1,679 others by the amplitude inequalities. All the certified squared distances have slack greater than $1.49\cdot10^{-9}$.

### Additional comparisons checked in December 2026

The [order-three equivalence](https://arxiv.org/abs/quant-ph/0606138) and the [question](https://qiqc-op.com/problem/op_f481af11654b3f28/) were checked against the single-copy, projective scope. The [IOL entry](https://lemmata.iol.berlin/grothendieck-lower-bounds/) still displayed its 14 December bounds on 24 December. The [IBB repository](https://github.com/istvanmarton/IBB/tree/722f1e292058e962fdef6c16563f91dce67e8998) still had the same two dimension-three examples. The two matrix comparisons below were run again. Neither the full value of $K_{\mathrm G}(3)$ nor the best threshold of the smaller spiral matrix follows from the new witness.

[Tomás Correia](https://doi.org/10.5281/zenodo.25418786) reports $K_{\mathrm G}(3)<1.44514021$. The source used here is [revision e45cab5](https://github.com/Toolbloxindex/solved-problems/tree/e45cab54e8306a3b2e5b89fc322f03aa332fb7c0/research/grothendieck-werner-cubic-bell-locality). The five input and code digests for order three match the upstream replay record. We replayed `sphere.part` in eight serial residue classes, then used `combine(3, ...)` from `verify.py`. We also replayed `verify_kg3` from `verify_grothendieck_werner_blind.py` with its four frequency groups run serially. After pairing classes $r$ and $r+4$ from the first run, all 51,120 integers agreed across four groups, 426 odd degrees, 15 profile pairs and two quantities per pair. In units of $10^{-12}$ both programs gave $691975720766$ for the first coefficient rounded down, $584646$ and $747945$ for the two charges rounded up, and $691974388176$ for the final lower bound rounded down. The final rounding is applied to the unrounded difference. The comparisons here concern dimension three and projective measurements only.

[Prospe Labs](https://github.com/Prospe-Labs/kg-window-bounds/tree/e8a22531146017c4fb24fffcdfc763ef281f414b) reports $K_{\mathrm G}(3)\le1.4451349$. The four sets of 601 coefficient intervals have nonempty intersections coefficient by coefficient. We checked the published hashes, reproduced all 1,204 entries in the multiplier table by the supplied integer program, and independently evaluated the four final quotients as rationals. The first rounds up to $1.4451348697207545$ at 16 decimal places. The [supplemental checker](audits/prospe.py) uses the published enclosures for the higher harmonics.

For a check directly relevant to $173/250$, even the first coefficient of the [31 published pairs](https://github.com/Prospe-Labs/kg-window-bounds/blob/e8a22531146017c4fb24fffcdfc763ef281f414b/model/J8b.json) is below the target before smoothing and corrections. For each boundary with colatitude $\pi/2+q(\phi)$, put $E=e^{2\mathrm i q}$ and take its Fourier coefficients with convention $e^{-\mathrm i k\phi}$. The first moment $m$ of the sign against probability area satisfies

$$
m_z=(1+\widehat E_0)/4,\qquad m_x+\mathrm i m_y=-\mathrm i\widehat E_{-1}/4 .
$$

Indeed, the transverse integral involves $q/2+\sin(2q)/4$, $q$ has no first frequency, and $\cos(2q)$ has only even frequencies. With the supplied probabilities the coefficient is $c_1=3\sum p_i m_i\cdot m_i'$. A separate [integer Laurent calculation](audits/first.cpp) gave

$$
0.69198302540806860<c_1<0.69198302540806913 .
$$

To reproduce the enclosure, multiply the preceding Taylor term by $2\mathrm i q/j$ through $j=24$, keeping all frequencies and truncating both components towards zero on a $2^{-60}$ grid. Each side has Fourier absolute sum below 2 for $2q$. Starting with $e_0=0$, the individual coefficient errors are bounded by $e_j=2e_{j-1}/j+2^{-59}$. Charge $(\sum_{j=1}^{24}e_j+2^{25}/25!)/4$ per moment coordinate. The enclosure lies inside the published first interval. Both this comparison and Correia's bound are on the local-model side of the problem. Neither reaches the specified visibility.

We also replayed [Yujie Zhang’s Appendix D verifier, version 1.1.0](https://github.com/yujie4phy/werner-locality-certificate/tree/6a153cc7593868b7df80baeb4d3bcb9155740469/axis). The exact check for Lemma 4 accounted for all 10,455 boxes. It excluded 5,044, covered 563 by a single axis in each box and covered the remaining 4,848 with 2,645 stored pseudo-POVM decompositions. This geometric certificate alone supplies no numerical bound on the order-three constant and no sign distribution for the visibility tested here. We use no part of it in the Bell inequality.

## What was compared

| Source | Relevant statement | Check or use here |
|---|---|---|
| [Marseille Team Maths, version 2](https://hexagonmath.org/2612.01243v2) | Section 11.1 gives the tangent-field inequality and the bound $K_{\mathrm G}(3)\le1.4452157418528$. Propositions 12.1 and 13.1–13.2 address restricted kernels and settings. | Rebuilt all 220 odd-degree layers for the 92 profile pairs using the latitude archive. Compared the model, scalar test and moments separately. Used the second variation and absolute-value tests in two of the new proofs. |
| [Pokutta, finite-order bounds](https://lemmata.iol.berlin/grothendieck-lower-bounds/) | $1.44434386422<K_{\mathrm G}(3)<1.445215237167$ at the [pinned revision](https://github.com/ZIB-IOL/lemmata/tree/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds). | The upper estimate uses the Marseille responses with a joint latitude law. The lower estimate uses 16 rotations. The same entry gives $1.44433356346$ with a finite matrix of order 810,000. Details of the two replays follow. |
| [Singh, version 3](https://hexagonmath.org/2612.01714v3) | Theorem 1.7 gives the visibility bound $0.692388556$. | Compared the theorem, its direction and its normalization. The dyadic estimate is stronger. The new arguments do not depend on Singh's numerical constants. |
| [Porto, Designolle and Quintino](https://arxiv.org/abs/2612.28059) | Equation (12) gives a projective model through approximately $0.6910630206081244$. The discussion on page 10 cites the stronger IOL interval. | Checked the exact rational comparison to the target and the direction of the inequality. The new calculations do not depend on the Capibara.jl software. |
| [Márton, Bene, Diviánszky and Vértesi](https://arxiv.org/abs/2611.22893) | Table 4 lists two trials in dimension three. | Checked the actual matrices, attained signs and two-sided vector bounds. See below. |

These comparisons give the baseline for the improvements. The results are bounded by the sources and versions examined. They make no priority claim against unpublished work.

### A common latitude law and separate laws

The [filter paper](paper/band.pdf) reuses the 72 matched pairs in the [first paper](paper/werner.pdf) and their original probabilities as a benchmark. Their starting point was the [Marseille archive](https://doi.org/10.5281/zenodo.25087810). Bounding omitted harmonics by their remaining energy times the largest omitted multiplier follows [Pokutta's profile-dependent latitude laws](https://lemmata.iol.berlin/grothendieck-lower-bounds/profile-latitudes/). The new optimization first fixes the probabilities and charges a common tail budget. It then changes the probabilities and finally bounds the best guarantee allowing both free probabilities and separate laws with the exact residual cost. The two ceilings refer to different optimizations.

Each [arithmetic path](band/README.md) computed 147,456 harmonic cross products and as many mean energies. For each profile pair, the sum over degrees of the absolute differences between the two calculations was below $1.06\cdot10^{-13}$ for the cross products and $1.04\cdot10^{-13}$ for the energies. The proof uses the component error lemmas independently of that agreement.

An initial trial allowance of $0.000148$ for omitted energy failed the projection check. The original mixture's actual omitted energy lies in $[0.000149236874,0.000149236996]$ and the revised mixture's lies in $[0.000149236953,0.000149237075]$. The final proof uses the respective budgets $0.000149237$ and $0.00014924$. Both multiplier calculations found the largest enclosed omitted term through degree 80,999 at degree 52,915. Monotonicity of the smoothing multiplier controls all later degrees.

The dual polynomial of degree 24,469 bounds the common-law guarantee for the original weights. An expansion at one gives 21 positive subintervals. The interpolation calculation covers the same polar region using 1,457 subintervals. The separate-law proof uses one list of multipliers, applies it to every row and certifies 18 intervals per row with each procedure. This includes singular laws and cancellations between pairs. The [first-moment sign test](paper/stationary.pdf) and the external sign-search coverage are not inputs to the local construction.

### Menus and support restrictions

[Marseille Team Maths, Section 13](https://hexagonmath.org/2612.01243v2) gives the fixed-column sign tests and the comparison through five columns. The [first paper, Section 7](paper/werner.pdf) gives a bound for six columns by polynomial inequalities on correlation matrices. The [five-column paper](paper/five.pdf) obtains the sharp value in that width. The [seven-axis argument](paper/weight.pdf) uses a uniform spherical approximation in dimension three and an explicit majority correction. The new profiles derive from the archived Marseille Team Maths data via the first paper’s boundaries. The proof uses the integer error lemmas in Appendices A and B of that paper. This result is independent of the dyadic searches.

The [two arithmetic calculations](weight/README.md) use the 9 pairs in `profiles.json`. The difference of their cross coefficients, summed in absolute value over 512 odd degrees, was at most $6.74\cdot10^{-14}$ on each pair. For $s=0.69433543443027$ the two uniform upper bounds on $|A(t)-st|$ were $0.001048439712796$ and $0.001048439712785$. Both include the cost between grid points. The printed bound $0.0010485$ gives $s/(1+16\cdot0.0010485/5)>0.6920135$. The rank argument uses [Lewis position](https://doi.org/10.4064/sm-63-2-207-212) with its finite-dimensional proof supplied. The parity calculation also constrains supports of size eight under the stated binary distance hypothesis.

The [revised paper, Sections 5–7](paper/weight.pdf) changes the sign law and the spherical approximation together for eight axes. The comparison against a cubic uses all $t\in[-1,1]$. For the nineteen pairs in `profiles8.json` the cross coefficients differed by at most $7.52\cdot10^{-14}$ in total per pair. Lower bounds for the scalar comparison after all errors were $0.000000072351189$ and $0.000000072190881$. Both exceed the $0.00000006$ used in the proof. These bounds and the earlier seven-axis proof have no search dependency from the nonlocality estimates.

For the polynomial calculation the two implementations enumerate the 143 row types by modular and integer elimination respectively. Both check the law's 4,410 nonconstant monomials, the 148 blocks of squared norms in `squares.json` and the orbit residuals. Rounded down in units of $10^{-12}$ the floors are 488497155 for the law, 18381727 on the row of eight ones and 6009955 at the weakest test `33322111`. The single-coordinate case follows directly from the four cubic coefficients. The sign law depends on the eight vectors. Its construction supplies no common distribution for arbitrary larger menus.

### Coefficient rank

The [rank paper](paper/rank.pdf) improves the earlier exclusion through rank four at $173/250$. It uses the [Lewis normalization](https://doi.org/10.4064/sm-63-2-207-212) and the arithmetic lemmas from the [spherical sign tests](paper/werner.pdf), with 26 pairs of profiles adapted from the same Marseille Team Maths data. The first-order identity is applied to the two weighted distributions of maximizing directions. In the second-moment estimate, $y$ has mean $d$. The uncentered estimate has a **positive** $d^2/2$ term. A preliminary calculation used the centered bound for the uncentered moment. The proof, optimization, data and both checks were corrected before release. Exact examples distinguish the two estimates.

For each pair the two projections agree to within $7.85\cdot10^{-14}$ in absolute sum over 512 degrees. The error in each weighted polynomial, including the projection allowance, is less than $10^{-5}$. The cosine and Legendre checks in the [archive](paper/arxiv/rank.tar.gz) give lower bounds $0.002083505$ and $0.001877083$ after the two interpolation charges, node errors and projection allowances. Both exceed the $0.0018$ required by Proposition 3.3. The [standalone checker](rank/README.md) uses no external search results. The argument gives a constraint on each individual inequality. The six-by-six identity matrix illustrates why the factorization test alone cannot decide larger ranks.

### Sectoral projections and moment constraints

The [sectoral paper](paper/sectoral.pdf) uses the first- and third-degree traces in a different optimization from choosing the best cubic Bell operator. It extends the maximizing-sign calculation of the [cubic paper](paper/cubic.pdf) from $t=1/2$ through $t=7/10$ in the normalization $\Pi_1-t\Pi_3$. The crossing needed for the sharp probability is at $0.674548121189<t<0.674548121192$. The threshold itself and the earlier cubic estimates are credited below. The [symmetry paper](paper/symmetry.pdf) supplied the degree-eleven coefficients and thirteen polygon rows. Both polygon calculations use [Pokutta's averaging argument](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/). This proof is independent of his large sign search.

The [new checks](sectoral/README.md) use a positive height basis and exact recovery of the required angular moments. Each of the two arithmetic paths checks 205 row bounds and 542 positive matrices. A separate comparison on meridians covers all heights from zero to $3/5$, using 245,414 and 239,640 cells respectively. Two periodic integrations with analytic tail estimates give $0.72411632061836<U_{7/10}<0.72411632061845$ for the unrestricted cubic norm. The two-trace optimum uses a hemisphere pair and a stationary pair. The additional fifth trace excludes equality. A feasible three-trace law is checked by rational matrix inversion and independently by Laurent coefficients and determinants.

At $173/250$ the opposition event uses all eligible poles simultaneously. A model for all finite menus would imply a measurable representation to which the condition applies. No particular choice of hidden variable space or rotational symmetry of its responses is assumed. The four-pair law is a feasible example for three traces only. These calculations give no unconditional change to the interval for $K_{\mathrm G}(3)$.

### Cubic kernels and third angular moments

[Bene and Vértesi](https://arxiv.org/abs/2609.35399) proposed the threshold conjecture for $s-cs^3$ and exhibited a cubic instability. [Marseille Team Maths, Theorem 1.3](https://hexagonmath.org/2612.01243v2) proved the threshold in dimensions three and four and obtained the quadratic order of the excess. Their Proposition 12.1 gives the ceiling $1.439399$ for odd polynomials through degree five. The [subsequent threshold theorem](https://hexagonmath.org/pdf/2612.03114) covers every dimension $d\ge3$. Its Corollary 2 and Section 8.1 show a strict improvement over the ratio at the threshold, without specifying the increment. These works already use first and third moments and pairs of opposite meridians.

The [cubic paper](paper/cubic.pdf) determines the maximizing signs for the entire interval $0\le c\le35/33$ in dimension three and the unique optimal kernel up to scale among all nonzero odd polynomials of degree at most three. The leading excess in the original kernel normalization is $(2/13)(c-1)^2$ as $c$ decreases to one from above. The optimal continuous vector-to-sign ratio is between $1.4288971157891$ and $1.4288971157893$. This sharp result for one class makes no change to the unrestricted numerical interval.

The [standalone package](cubic/README.md) starts from the analytic reductions in the paper. One graph calculation covers 120 height intervals and 15,873 vertical cells by a saturating flow. A second covers 96 height intervals and 9,618 vertical cells by an allocation of all pair costs. An early mesh left cells next to the moving boundary unresolved. The final two proofs partition by physical distance on both sides and retain the quadratic cost close to zero. Both include the limits between the height samples. The integrations enclosing the optimal parameter use separate height equations and two full-period rules with analytic error bounds.

The finite transfer adapts the positive filter of [Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/) and the taper from the [symmetry paper](paper/symmetry.pdf). The two polynomial calculations give the same zonal score lower bound $1907625136775833/2750543864640000$. For the third-moment condition the two grid comparisons use 160 and 80 cells, respectively. The conclusions at $173/250$ concern the specified finite coefficients and necessary conditions for individual decompositions. No part of the cubic certificate relies on the large dyadic searches.

### Rotations of individual responses

The [symmetry paper](paper/symmetry.pdf) uses exactly the degree-eleven kernel of the first paper. The earlier argument handled half-turns and odd rotations of order at least seven. The new calculations handle orders three and five with a common bound of $0.691999$. Symmetry of the projected conditional mean on either side suffices. This hypothesis is stronger than invariance of the average correlation under simultaneous rotations.

The [data](symmetry/rotor.json) use 56 reference functions for order three and 31 for order five, with 13 sets of matrices. The [two checks](symmetry/README.md) cover the continuous domains with chains of overlapping ellipses and a separate rectangular sweep. The first covers 208 strips and 123 strips respectively, with 6,282 angular rows. The second covers 799 and 589 strips, with 7,065 angular rows. After interpolation and rounding, the fractions of the allowed losses used were at most $0.5398$ and $0.8948$ respectively.

For small first moments, the computation adapts the 13 regular polygons of [Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/) to this kernel. The resulting price is $53279524261/96096000000$ plus $0.38392636$ times the squared first-moment norm of the half-sum of the two responses. The degree-one correction applies only to the positive channel. A preliminary version of both checkers also allowed the correction in the negative channel. The final checks enforce the stronger negative-channel comparison and reproduce the same price. Both recompute the maxima and infinite tails. This part does not rely on the dyadic exclusion tables.

The positive filter from the same line of work yields a finite test with $2^{22}$ measurement axes per party. With the quadratic taper in the paper, its exact coordinate score is $(4196350/4196353)^2$. Multiplying by $173/250$ beats the **restricted** score bound by $186127072609/17609378500609000000$. This is a constraint on representations of a candidate local table. The restricted estimate by itself gave no violation against arbitrary signs. The finite-test paper proves the corresponding unrestricted sign bound and includes integer rounding.

## Reproducing the earlier estimates

Download the [latitude archive](https://raw.githubusercontent.com/ZIB-IOL/lemmata/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds/certificate-k3-latitudes/verification.zip) and [dyadic archive](https://raw.githubusercontent.com/ZIB-IOL/lemmata/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds/certificate-k3-dyadic/verification.zip) from the pinned revision. The expected SHA-256 digests are

```text
a4ceb8d96c96c253c7b3a50cf4e604451a5624910d2ccd1751d2c7f530108974  latitudes.zip
fefcddee164a2cbc33b49fa2b649d53f0a2943a6caf0543445da9a1749c8b292  dyadic.zip
```

Run `python3 checks/previous.py latitudes.zip dyadic.zip`. It validates both digests before reading the data and executes none of the upstream programs. The original authors' checks are separate. For those, extract each archive in its own directory and follow its README or REPLAY instructions. The full commands are `bash replay.sh full` under `KG3-Marseille` and `bash replay.sh 4 full` in the dyadic directory. The latter includes an expensive exhaustive search.

### Latitude laws

The complete upstream order-three recomputation passed, with `individual.json` matching `f564b9f1b9420641b70b27fe7484a0e1a917a2024f13f3d77d9b834a2bd0e886`. We also reproduced the two comparisons in the archive for the older fixed kernel and the coordinate score through degree 13. The latter bound, $1.44513429$, exceeds $250/173$.

Our separate scalar calculation uses the archived interval table. It computes the squared character filter by integer convolution, then bounds the latitude averages with the Legendre recurrence. At $|x|\le1$ the recurrence contracts the seminorm $(u^2+v^2-2xuv)^{1/2}$ on consecutive values. A perturbation of one unit inserted in the second coordinate can therefore affect the value after $k$ further steps by at most $k+1$ units. Indeed, $|v-xu|$ is bounded by the seminorm, so the absolute value can grow by at most one per step. Summing the rounding errors gives the triangular bound in `previous.py`. For each profile the maximum unused multiplier is charged against its remaining energy. For the original and joint laws, respectively, the resulting lower visibility bounds rounded down to 20 places are

$$
0.69193821451045936445,\qquad 0.69193845614357965490.
$$

Separately, `previous.py` reconstructs the 184 response functions and compares the 20,240 cross-product centers obtained with the new integer evaluator to the earlier enclosures. All lay inside. This center comparison checks consistency. The full upstream recomputation and the scalar comparison use the enclosure endpoints.

### Dyadic rotations

Two conclusions from [Pokutta's dyadic proof](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/) enter the angular argument in the paper. They are the small first moment bound $0.691273$ and the cap bound $0.692350000006$, including the meridian error. The unrestricted **local** model, the restrictions on possible violating measurements, and the exclusions for restricted kernels and response families are independent of these searches.

**Small first moment.** The code reads the 13 lag arrays as literals. `words.cpp` enumerates the first antipodal string up to simultaneous negation and, for paired polygons, every second string in Gray order. There is no pruning by rotation. For single strings $r\le22$, for paired strings $r\le13$, and each weight is bounded by $10^8$. Even summing $4r^2$ signed terms stays below $2^{38}$. The total polygon price, including the offset, is $441748986381/800800000000$.

For a separate spectral calculation `circles.py` uses the generating function of the Legendre polynomials, expanded in the two factors with phases $\pm\theta$. With $d_j=\binom{2j}{j}/4^j$ this yields

$$
P_n(\cos\theta)=\sum_{j=0}^n d_jd_{n-j}\cos((n-2j)\theta).
$$

For odd $n\le3601$ we pair conjugates. The scale is $D=2^{120}$. The floor of $D\pi$ is bracketed by the alternating series for $16\arctan(1/5)-4\arctan(1/239)$ with 70 terms each. On the first quadrant the angle error costs at most one unit in the cosine. The first Taylor recurrence step uses the full scale. Thereafter the multiplier is at most $(\pi/2)^2/12<1/4$, so each floored term errs by less than two units at the approximated argument. The omitted series costs less than one unit after degree 100. Each $d_j$ is floored to one unit. The charge of 512 units per product thus covers all errors before addition with the absolute lag weights.

For the infinite tail let $n=2m+1$ and $u=\sqrt{\sin\theta}\,P_n(\cos\theta)$. The Legendre equation gives

$$
u''+V u=0,\qquad V=(n+1/2)^2+1/(4\sin^2\theta).
$$

The derivative of $u^2+(u')^2/V$ is $-V'(u')^2/V^2\ge0$ up to $\pi/2$. At $\pi/2$ the energy is $n^2 d_m^2/V(\pi/2)\le d_m^2\le1/(3m+1)$. The last inequality follows by induction using $d_{m+1}/d_m=(2m+1)/(2m+2)$. Consequently at $\theta=j\pi/q$ with $0<2j<q$, using $\sin\theta\ge2j/q$,

$$
|P_n(\cos\theta)|^2\le\frac{q}{(3n-1)j}.
$$

The code uses this bound from $n=3603$ on and keeps the value at zero angle exact. The two spectral weights are nonnegative at every odd degree from 15 on. The remaining scalar subtraction in the dyadic proof gives an upper bound $0.691272088520184$ at the first moment cutoff $0.584$.

**Meridian rows.** `meridian_rows.py` checks the header constants and all 142 rational phases. It uses the differentiated Legendre recurrence and the bracketed positive roots of $P_{70}$. Rotating the paired real coefficients with exact rational phases and enclosing the row residuals in equation (4) gives an absolute error sum at most $3.805308\times10^{-12}$. The sum of the 142 Euclidean row lengths is at most $3.081613994487504$.

**Search coverage.** We retain the published cap theorem as a cited input. The following additional checks were run outside `previous.py` with the dyadic verification package.

* The analytic checks passed and both regenerated grids matched the archived digests.
* All 142 ordered lists reconstructed from the archive matched their recorded hashes. They contain 139,798,241 leaves with 2,711,727 distinct signings. In a fresh cycle-zero search the 56,306,183 internal nodes and 975,601 leaves gave the signing digest `e8bfe86e0d499446a7621b343d6c854913185dc0a19b7b2f7a0945d4aac300d6`.
* A second regeneration, for cycle one, visited 71,118,601 internal nodes and produced 967,092 leaves. The SHA-256 digest of `start1.bin` was `37da0bc1ecdf4e0dab535f0a6b8419bae609a40a8d152f08a786a993b762e412`, equal to the recorded digest.
* Rescoring all 2,711,727 signings on the 173,056-column grid reproduced all 241,610 survivors. The file digest is `af8e144704d34868cb0012e768ee466bd2b82bbb0c905363183948b66ac9c57a`.
* Rerunning the first 64 of 1,450 batches at the pair stage selected 10,969 inputs and reproduced the corresponding 58,842 output lines of `pairs.txt` byte for byte. The SHA-256 digest of those lines in archived order is `adc369623c48dc6ae75ecfdd50ca3bad5a1bd679575c13b304d1543822021086`.
* The first four of 3,838 batches at the next stage extended 766 reduced pairs, reproducing seven quadruples (SHA-256 `11e83795c7151a82f08e006091c33c14d169173ef0816be290af39b15f67a7cb`). Extending 246 quadruples from the first three of 6,077 batches at the following stage reproduced the empty list for those inputs.
* Checking the 24 archived last-stage inputs excluded every extension, with largest upper bound $11075114291147913<11077599088000000$.

The local port used single-threaded Clang, a wall-clock replacement for OpenMP timing, and explicit integer types for compiler compatibility. List hashes verify the supplied outputs. They cannot establish that an omitted branch was infeasible. We have not regenerated all 13,503,880,119 internal nodes or all intermediate extension trees. The angular improvement and the finite witnesses therefore have a different replay scope from the self-contained local model.

### Transfer to a different spherical kernel

The [transport paper](paper/transport.pdf) uses more of the proof than the cap number alone. In addition to the small first moment estimate, it uses the meridian identities, the comparison preceding the cutoff substitution, the exhaustive cyclic union and the absence of a nested sequence of high integer pairings against one common sample vector. These are specified in Section 2. The cited search dependency is the same one whose replay coverage is described above. The new checker matches the original row and weight tables to their archived digests.

The change of filter uses 8,192 Fejér heights, continuous longitudes and a positive transfer to the 416-by-832 grid. Two calculations, using different harmonic recurrences, longitude integrals and positive definiteness tests, gave the same rounded Gram digest and a total ring discrepancy at most $198\cdot10^{-15}$. The coarse loss is below $0.000026001$, preserving the required signing in the cyclic union. The fine loss is below $0.000000641$ before the existing table rounding allowance. The modified cap bound is $0.692348517$.

The two angular calculations round upward to $0.6923181499376219$ and $0.692318150956482$. The paper uses $v_c<0.692318152$ and $K_{\mathrm G}(3)>1.44442262$ to leave room for rounding in the printed estimates. For the new 600,000-setting matrix the certified ratio exceeds $1.44442$. The [data and checker](transport/README.md) include an entry evaluator. Neither this ratio bound nor the continuous comparison decides $173/250$.

### Conditional absolute values

The [conditional estimate](paper/gain.pdf) replaces the angular argument after the modified cap in Proposition 4.1 of the [transport paper](paper/transport.pdf). It uses the same exhaustive cyclic and extension results of [Pokutta](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/) described above and the same small first moment estimate. A separate axis distribution and the gain from taking signs before averaging give $v_c<0.6923157$ and $K_{\mathrm G}(3)>1.44442773$. The input $173/250$ was between the two visibility bounds at that stage.

The [two computations](gain/README.md) obtain the conditional masses and moments with different Gauss weight formulas and different polynomial bases. Interpolation with second and fourth derivatives bounds all angles. During development, direct integration exposed a conversion error in the cosine implementation. The separate arithmetic review then exposed a missing $zP_0=P_1$ contribution in the Legendre second derivative. Both corrections precede the release. The checks include a shared numerical comparison of one conditional mass and drift, and an exact endpoint test on every differentiated Legendre list. The two proofs use 2,327 and 2,325 active cells out of 4,096. Using only the printed error allowances bounds the spherical sign score by $69235084700701/100005076790000<0.6923157$.

The finite comparison uses the unit vectors along the cell centroids. Every symmetric integer rounding within one unit works at scale $10^{24}$. After simultaneous rounding allowances, the normalized excess of visibility times vector score over the sign bound is greater than $9.4\cdot10^{-9}$ for 570,000 settings at $0.692317$ and $2.23\cdot10^{-9}$ for 2,450,000 at $0.692316$. The [archive](paper/arxiv/gain.tar.gz) contains an interval calculator for individual entries. The analytic estimate applies to the whole matrix in each case.

## First moments for the degree-eleven test

The [first moments paper](paper/stationary.pdf) uses the same six multipliers as the [first paper](paper/werner.pdf), equation for $k_*$ in Section 8. The [symmetry proof](paper/symmetry.pdf) already excludes either response having rotationally symmetric projections through degree eleven. The new restrictions concern the norm of the degree-one projection of the average, for arbitrary responses. The parameter $s$ ranges over possible first moments of signs. It is distinct from the visibility.

Both [offline calculations](stationary/README.md) enumerated the 13 polygon tests from [the earlier calculation](https://github.com/nazeeh111/open-physics/tree/e157c7c36aac53ae7c1cba52198baae7ec3ec992/problems/werner-projective/symmetry), following [Pokutta's polygon construction](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/). They do not require the large dyadic search. Near the hemisphere each path checked 209,088 comparisons covering the critical angular amplitudes and all intervening heights. For the latitude variations both calculations used the same 14 nodes. Their 1,092 and 1,512 frequency tests respectively, followed by interval checks, cover all 13 gaps between them. The upper endpoint in $s$ excludes a global maximizer by variation of both responses. It does not assert a uniform score bound there for arbitrary pairs.

The first-moment calculation left $0.004<s<0.1$ for a possible maximizer at score $0.692$ or higher. The [finite-test paper](paper/violation.pdf) closes this case.

## The 49,152-setting matrix and related games

The [spiral grids paper](paper/spiral.pdf) studies the integer matrix $Z$ of [Pokutta, Sections 15.3–15.4](https://lemmata.iol.berlin/grothendieck-lower-bounds/). The [matrix archive](https://github.com/ZIB-IOL/lemmata/blob/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds/rotation-residual/eleven-degrees.zip) and [comparison archive](https://github.com/ZIB-IOL/lemmata/blob/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds/rotation-residual/classical-comparison.zip) contain byte-identical matrix, sign and family data. All 17 and 116 outer manifest entries checked, as did 66 entries of the inner comparison manifest. The matrix archive's verifier reproduced its recorded output. A separate integer reconstruction gave the same two feature digests, rational score $q$, original signing score $17950791945408718420227504$ and positive minimum signed fields $44568565522110435$ and $16390257468319336$.

| Quantity | Earlier comparison | Current comparison |
|---|---|---|
| Attained sign score | $17950791945408718420227504$ | $17950847275605121507560570$ |
| Upper bound for $C(Z)$ | $19187072374859300833198981$ | $18874477951918691844096000$ from the singular transform, or $18014270506371935024814489$ using the dyadic theorem |
| Original vector score divided by $C(Z)$ | $1.35198982869618<q/C(Z)\le1.44510207528210$ | $1.4400098<q/C(Z)<1.445097622$ using the dyadic theorem |
| Upper bound in all vector dimensions | $1.4451026363631$ | $1.445097841$ |

The earlier upper bound for $C(Z)$ is quoted from Section 15.4. We checked its ratio arithmetic. The GNU/Linux transfer program and exhaustive Rust searches were not rerun. Both new upper bounds for $C(Z)$ prove the earlier inequality directly. The [offline calculations](spiral/README.md) independently construct the matrix and check the new estimates. The stronger one imports the continuous sign bound of [the conditional estimate](paper/gain.pdf). Both use exactly its 257 axis integers and eleven multipliers with probability area measure. The other uses the inequality of [Singh, Theorem 1.1](https://hexagonmath.org/2612.01714v3), derived in Section 8.2. The upper bounds on the vector-to-classical ratios use neither sign theorem.

For arbitrary coefficients the archive's upper bound of $1.4451078676575$ fixes the vectors. Its bound of $1.4454316117514$ with free vectors assumes first-degree dominance. The new bound of $1.4451034$ covers every nonzero real coefficient list with free three-dimensional unit vectors. It also holds in arbitrary dimension when the remaining coefficients have magnitudes at most $1.1$ times the first. The proof uses 433 sign pairs and 189 linear systems. The first sign pair improves the earlier score by more than 3.082 parts per million. Both parties are best replies and the minimum signed fields are $59026164234330758$ and $11174118902330334$. A simultaneous change on both sides could still improve the score.

The comparison archive also provides five games from the KG3 collaborator and their diagonal vector bounds. For each matrix we scored the supplied Alice signs against an exact Bob best reply. We formed an integer lower bound for the Schur complement of the diagonal vector certificate at scale $2^{96}$, subtracting the row count on the diagonal to cover entrywise floors. After subtracting an integer triangular factor times its transpose, each remainder was strictly diagonally dominant with positive diagonal. This gives the following outward bounds without an exhaustive classical search.

| Dimensions | Attained sign score | Upper bound for $Q_\infty/C$ |
|---|---|---|
| $46\times126$ | 14335373469542 | 1.4331142778866606 |
| $81\times126$ | 19824502844868 | 1.4378182335000169 |
| $96\times126$ | 22873104234556 | 1.4385487764580394 |
| $96\times321$ | 54658265666428 | 1.4399184424388734 |
| $106\times321$ | 63355344236078 | 1.4404189814772760 |

These five games cannot violate the target inequality. The larger spiral test still straddles the target. None of these comparisons changes the global visibility interval.

## Integer examples and other claims

A [comparison of the two later commits](https://github.com/istvanmarton/IBB/compare/2da2732ac90cfa9eb52eeaff92b349fedb9d3daa...722f1e292058e962fdef6c16563f91dce67e8998) checked again on 24 December 2026 shows changes to the initial bound for strategy recovery in `IBB.c` and `IBB_WS.c`. Neither commit changes the examples. The independent vector bounds below and the attained sign scores use the matrix data directly.

We compared [the two IBB files](https://github.com/istvanmarton/IBB/tree/2da2732ac90cfa9eb52eeaff92b349fedb9d3daa/Examples) to Table 4 of [arXiv:2611.22893](https://arxiv.org/abs/2611.22893). The 81-by-321 example is credited there to Sébastien Designolle. The sign values below are attained. The vector lower bounds use rational directions, and the upper bounds use positive semidefinite dual matrices. See `python3 checks/verify.py --only matrices`.

| File | Attained sign score | Strict interval for the vector maximum |
|---|---:|---:|
| `M97.txt` | 1,392,129 | $(2000019.04670521,2000019.04670537)$ |
| 81 by 321 | 320,975,385 | $(461802238.550103,461802238.550134)$ |

In the order of the table the dual sums $\sum p_i+\sum q_j$ are $40000380934107260$ and $9236044771002664376$. Dividing by $2\cdot10^{10}$ gives the vector upper bounds before rounding. Dividing again by the respective attained sign values gives upper bounds strictly below $1.4366621532239$ and $1.4387465834807$, by more than $5.14\times10^{-14}$ and $5.95\times10^{-14}$ respectively.

Thus neither integer file can witness the target, even if the supplied signs were suboptimal. The first interval excludes the score 2,000,072 reported in Table 4 for the 97-by-97 example. This is a discrepancy for that integer file. The distinct high-precision result of [Designolle, Vértesi and Pokutta](https://doi.org/10.1103/m5mn-c5dx) is unaffected.

## Five columns

[Li](https://arxiv.org/abs/1712.08506) treated two to four settings on both sides. [Marseille Team Maths](https://hexagonmath.org/2612.01243v2), Propositions 13.1–13.2, give the exact four-column constant and the bound $K_{d,5}\le1.43933537526$ with unrestricted row count. Their numerical prediction following Proposition 13.2 is the lower endpoint $\sqrt2$. The value with $d=2$ also follows from [Krivine’s planar result](https://doi.org/10.1016/0001-8708(79)90017-3). The [CHSH example](https://doi.org/10.1103/PhysRevLett.23.880) gives the lower bound for every $d\ge2$.

The first [Werner paper](paper/werner.pdf) gives the five-column upper bound $125/88$ by polynomial sign probabilities and sums of squares. The [companion](paper/five.pdf) reaches $\sqrt2$ with a different probability assignment. It uses the same reduction to absolute-value tests and eliminates all unspecified four-point moments. All 4,843 cases are covered by the [two checkers](five/README.md), including the exceptional triangle decompositions. The equality classification uses those exceptions. The separate sparse-row bound uses the [random hyperplane construction](https://doi.org/10.1145/227683.227684) on enlarged vectors.

Theorem 4 of [Franchi Viceré](https://zenodo.org/records/19482800) claims a $\sqrt2$ plateau through square order 18. The [accompanying code](https://github.com/ChristianFranchi/Brahman/tree/4830cf58dd5c7e57ade9513c9bb9c3f0f9973bc1/Mathematics/Grothendieck-Defect) in `verify_plateau.py` and `cutting_plane.py` uses a fixed objective $UV^{\mathsf T}$ from an embedded two-by-two Hadamard example. Solving the sign-constrained linear program for one such objective leaves the supremum over vector assignments unbounded by that argument. We could not verify the claimed universal conclusion from those certificates. Square order is also a different restriction from allowing arbitrarily many rows at a fixed number of columns.
