# Two-qubit Werner states under projective measurements

**No. At $v=173/250=0.692$ the Werner state is Bell-nonlocal.** The [computer-assisted proof](paper/violation.pdf) gives a finite test with $2^{22}=4,194,304$ binary projective settings per party, one copy per trial, no filtering and no postselection.

[Paper](paper/violation.pdf) · [LaTeX](paper/violation.tex) · [Source with all data and code](paper/arxiv/violation.tar.gz) · [Standalone verification](violation/README.md) · [Earlier bounds and replay scope](PRIOR.md) · [P15](../../RESEARCH_PLAN.md#p15)

## The violation

Take $N=2048$. At each positive root $z$ of the Legendre polynomial $P_N$, take all $2N$ longitudes $j\pi/N$. Alice and Bob use the same unit vectors. Equations (46)–(47) in [Section 7](paper/violation.pdf#page=17) and three small [integer tables](violation/matrix.json) specify every setting and coefficient. The $2^{44}$ entries can be computed individually.

Let $C$ be the absolute maximum over deterministic sign lists and $Q$ the absolute score of these vectors. The estimates are

$$
Q\ge Q_-=2^{80}\left(\frac{4196350}{4196353}\right)^2-2^{45},\qquad
C\le C_+=\left\lfloor 2^{80}\frac{691999}{10^6}\right\rfloor+2^{45}.
$$

Thus $C_+/Q_-<0.69199998948$. The singlet correlations have a minus sign, so one can use $-M$ for the Bell functional. The strict margin, including all rounding allowances, is

$$
173Q-250C\ \ge\ \frac{55991375758124702711556903012226}{17609378500609}>0.
$$

The proof bounds a degree-eleven spherical operator on **all** measurable responses of magnitude at most one. It treats the third and fifth angular moments together. A comparison with two reference graphs allows changes of sign anywhere on the sphere. A second argument varies the latitude at a maximizing pair. The two verification paths check the continuous ranges and the integer matrix. This construction needs no external search result.

Taking a limit through finite menus gives $K_{\mathrm G}(3)>10^6/691999$. Together with the [whole-sphere local construction](paper/band.pdf), this gives

$$
0.69198527604950 < v_c < 0.691999,\qquad
1.44508879 < K_{\mathrm G}(3) < 1.445117453523.
$$

The exact threshold and the smallest violating menu remain open. The explicit local model at $0.691985276049$ uses three Gaussian perturbations. The previous upper endpoint $0.6923157$ used the [conditional sign estimate](paper/gain.pdf) and discrete results from [Pokutta's dyadic rotation proof](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/).

## Earlier results

The earlier papers and their checkers retain the conclusions available at their respective revisions.

[Original paper](paper/werner.pdf) · [LaTeX](paper/werner.tex) · [Source and ancillary files](paper/arxiv/werner.tar.gz) · [Reproduction guide](checks/README.md)

**A finite Bell test with 49,152 settings per side.** For the eleven-block integer matrix $Z$ of [Pokutta, Sections 15.3–15.4](https://lemmata.iol.berlin/grothendieck-lower-bounds/), let $C$ be the maximum over signs and $q$ the score of the original vector strategy. The new bounds give

$$
1.4400098<q/C<1.445097622,\qquad Q_\infty(Z)/C<1.445097841.
$$

The first inequality uses the earlier dyadic theorem. A separate argument gives $q/C>1.37438$ without it. An improved signing and a weighted estimate give the two upper bounds. The ratio for any nonzero real reweighting of all eleven blocks, with both lists of directions free in three dimensions, is below $1.4451034$. These bounds concern the two fixed feature tables. The target $250/173$ lies inside the interval for $q/C$.

[Spiral grids paper](paper/spiral.pdf) · [LaTeX](paper/spiral.tex) · [Source and data](paper/arxiv/spiral.tar.gz) · [Two integer calculations](spiral/README.md)

**A common spherical filter and its limits.** Both parties use the original 72 matched pairs of response functions, now with 71 positive probabilities. One party randomizes the internal direction using 47 latitudes followed by polynomial smoothing. Every trial returns both signs. The improvement over the original $v_c>0.691985193865$ uses the remaining harmonic energy to bound all omitted terms.

For the original probabilities and specified tail allowance, the best guarantee over all common latitude laws lies between $0.69198527431773$ and $0.69198527509$. Changing the probabilities beats that ceiling with the same filter. Even with arbitrary weights, separate laws for the matched pairs and exact charging of every absolute residual, the guarantee stays below $0.691985541$. This ceiling is specific to that construction.

[Filter paper](paper/band.pdf) · [LaTeX](paper/band.tex) · [Source and data](paper/arxiv/band.tar.gz) · [Two independent calculations](band/README.md)

**Upper bound from conditional absolute values.** In the spherical sign test, the optimal response can depend on the axis used for quadrature. Conditioning on the signed Gauss height gives a lower bound on the extra score near the zeros of a comparison field. A derivative estimate controls the remaining error over all 4,096 closed angular intervals. This improves the transport result $v_c<0.692318152$. Normalized cell centroids give finite violations at $0.692317$ with 570,000 axes per party and at $0.692316$ with 2,450,000.

[Conditional estimate](paper/gain.pdf) · [LaTeX](paper/gain.tex) · [Source and data](paper/arxiv/gain.tar.gz) · [Two independent checks](gain/README.md)

**Earlier transport bound.** The transport paper changes the harmonic multipliers while retaining Pokutta’s search tables. One conditional expectation vector works for every rotation. Two integer calculations bound the errors uniformly, including all the unsampled frequencies. The new bound replaces the first paper’s $v_c<0.692319635$.

[Transport paper](paper/transport.pdf) · [LaTeX](paper/transport.tex) · [Source and data](paper/arxiv/transport.tar.gz) · [Two arithmetic checks](transport/README.md)

**First moments of maximizing signs.** For the [degree-eleven test](paper/stationary.pdf) define $s=1/2-\|\Pi_1((f+g)/2)\|_2/\sqrt{3}$ using probability area and a positive score. Every maximizer has $0.001<s<0.1$. All pairs with $s\le 0.004$ score below $0.6919999$. Consequently a maximizer reaching $173/250$ would have $0.004<s<0.1$. The upper endpoint uses stationarity. The [new proof](paper/violation.pdf) covers this interval.

[First moments paper](paper/stationary.pdf) · [LaTeX](paper/stationary.tex) · [Source and data](paper/arxiv/stationary.tar.gz) · [Two exact calculations](stationary/README.md)

**A necessary condition on local responses.** Reverse Bob's outcomes to make the correlations positive. For a pole $e$, use perpendicular coordinates and let $Z_j(f)=\int (x_1+i x_2)^j f(x)\,d\sigma(x)$ with probability area on the sphere. Write $X_j(e)=\operatorname{Re}(Z_j(f)\overline{Z_j(g)})$. A jointly measurable local model at $173/250$ would need probability greater than $0.367892968077$ that **every** pole with $X_1(e)\le 0$ has $X_3(e)<0$. This includes the axes of the individual dipoles. For the explicit menu of 1,024 axes per side in Section 7.3, every local decomposition would give probability greater than $1/3$ after the stated extension.

With only the first and third harmonic traces prescribed, the exact minimum probability is in $(0.367892968077,0.367892968079)$. Prescribing the fifth trace raises that minimum strictly. Four pairs of signs show the three-trace minimum is below $0.39583832$. Neither relaxation enforces the higher traces needed for the Werner kernel.

The proof determines the maximizing signs for $\Pi_1-t\Pi_3$ through $t=7/10$ and gives sharp norms for modified operators about any prescribed axis. In the degree-eleven test the deletion of the paired angular orders $\pm l$ in degrees $l=1,3,5$ gives norm $36280087644741/52428800000000$. The finite-test paper bounds the original operator with all orders present.

[Sectoral harmonics paper](paper/sectoral.pdf) · [LaTeX](paper/sectoral.tex) · [Source and data](paper/arxiv/sectoral.tar.gz) · [Standalone checker](sectoral/README.md)

**The cubic optimum.** The largest vector-to-sign ratio of a continuous odd cubic kernel on the two-sphere lies in $(1.4288971157891,1.4288971157893)$. Up to scale it is attained only by $s-cs^3$ with $1.0542623423130<c<1.0542623423132$. The proof determines the maximizing signs for $0\le c\le35/33$. It covers arbitrary measurable responses, including those that break rotational symmetry.

At $173/250$ there is a separate condition on a potential local model. Reverse Bob's sign and use the pole along the first moment of the half-sum of the responses. Section 7 proves that the complex third angular moments must have negative real inner product on at least $8/225$ of the hidden-variable probability in any jointly measurable sphere model. It explains why locality for all finite menus would imply the existence of such a model. On the explicit $1024$-axis menu per side the corresponding probability after smoothing must exceed $2.393\%$. These were necessary conditions on a hypothetical model.

[Cubic paper](paper/cubic.pdf) · [LaTeX](paper/cubic.tex) · [Source and data](paper/arxiv/cubic.tar.gz) · [Independent replays](cubic/README.md)

**Asymmetry in a local model.** At $173/250$ a jointly measurable sphere model would have to spend more than $6.6\cdot10^{-6}$ of its probability on hidden variables for which neither conditional mean has a nonidentity rotation fixing its projection onto the first six odd degrees. The axis and the party with the symmetry can vary from one hidden variable to the next. The law of the response pair can still be rotation invariant. A finite form of the obstruction uses $2^{22}$ axes per party.

[Symmetry paper](paper/symmetry.pdf) · [LaTeX](paper/symmetry.tex) · [Source and data](paper/arxiv/symmetry.tar.gz) · [Offline checker](symmetry/README.md)

**Eight measurement axes.** Locality holds through $v=0.692007$ when one side uses up to eight distinct lines and the other has any finite menu. The model combines nineteen spherical rules with a law on eight signs determined by the Gram matrix. It also works on blocks of up to eight columns that satisfy the tree condition in Corollary 5.3.

A separate construction uses a majority of seven independent signs. It gives locality through $0.6920135$ on specified input pairs with at most seven pairs per row or at most seven per column. This includes complete menus with at most seven axes on either side. For $173/250$ a violating matrix needs rank at least six and an absolute entry sum greater than $3.21879$ times its sign maximum.

[Eight-axis paper](paper/weight.pdf) · [LaTeX](paper/weight.tex) · [Source and data](paper/arxiv/weight.tar.gz) · [Independent checks](weight/README.md)

**Coefficient rank.** For every nonzero finite real matrix of rank at most five, $C>0.692004Q_3$. Here rank refers to the Bell coefficients. Both menus can be arbitrarily large. The proof combines a relation between the maximizing directions with two weighted sums of spherical correlations and a Gaussian sign test.

[Rank paper](paper/rank.pdf) · [LaTeX](paper/rank.tex) · [Source and data](paper/arxiv/rank.tar.gz) · [Offline checker](rank/README.md)

**Five measurement lines have a sharp answer.** The companion proves $K_{d,5}=\sqrt2$ for all $d\ge2$ and arbitrarily many rows, with a characterization of all equality cases. This strengthens the five-line part of the first paper. For the Werner state it gives exact locality up to and including $1/\sqrt2$ on these menus. The numerical conjecture and earlier bound for this width are in [Marseille Team Maths, Section 13](https://hexagonmath.org/2612.01243v2).

[Five-column paper](paper/five.pdf) · [LaTeX](paper/five.tex) · [Source and data](paper/arxiv/five.tar.gz) · [Two exact verifiers](five/README.md)

## Why the exact threshold matters

For a finite real matrix $M$, let $C(M)$ be the largest absolute sign score and $Q_3(M)$ the largest absolute score with signs replaced by inner products of unit vectors in $\mathbb R^3$. The real order-three Grothendieck constant is the supremum of $Q_3(M)/C(M)$ over all nonzero finite rectangular matrices.

For measurements along $u_i,w_j$ the correlation is $-v u_i\cdot w_j$. The local correlation arrays are the convex hull of the products $a_i b_j$ with entries $\pm1$. Multiplying both output lists by a shared independent fair sign sets both means to zero while preserving each product. The resulting probability is $(1-ab\,v u_i\cdot w_j)/4$. Separation from this centrally symmetric polytope gives the [Acín–Gisin–Toner criterion](https://arxiv.org/abs/quant-ph/0606138), including equality,

$$
v_c=1/K_{\mathrm G}(3),\qquad
\rho_{173/250}\ \text{is local for every finite menu}
\iff K_{\mathrm G}(3)\le 250/173.
$$

The critical constant at this visibility is $250/173=1.4450867052\ldots$. The new lower bound $10^6/691999=1.4450887934\ldots$ exceeds it. The remaining interval for $v_c$ has width $0.00001372395050$.

## Results and limits

Unqualified section numbers in the table refer to the [original paper](paper/werner.pdf).

| Scope | Result | Paper |
|---|---|---|
| All sign assignments | The integer test has $C/Q<0.69199998948$ for the stated unit vectors. Its continuous counterpart gives $v_c<0.691999$. | [Finite test, Theorems 1.1 and 1.2](paper/violation.pdf) |
| All directions and menu sizes | The reweighted model gives $v_c>0.69198527604950$ with a three-step construction at $0.691985276049$. | [Filter paper, Theorem 1.1 and Section 3](paper/band.pdf) |
| Optimizing latitude laws | For the 72 matched pairs the best guarantee from the first coefficient minus all absolute residuals is strictly below $0.691985541$. | [Filter paper, Theorem 7.1](paper/band.pdf) |
| Earlier model | A mixture of 72 pairs, a positive polynomial filter and a shared diffusion give the earlier local bound. The first Gaussian alternative attains $0.691985180778$. | Sections 2–3, Appendices A–B |
| Spiral grids | The normalized first three columns give an explicit unit-vector strategy. To certify a violation it suffices to prove $C\le17950985569572508881113493$. The current attained score is $17950847275605121507560570$. | [Spiral grids, Theorems 1.1–1.2](paper/spiral.pdf) |
| Finite odd cubic tests | $C>0.6921498\,Q_3$ for the nonzero odd cubic kernels with positive quadrature rules of even strengths at least 6 and 32 in either order. The conclusion is specific to the stated coefficient matrices. | [Cubic paper, Corollary 6.1](paper/cubic.pdf) |
| Kernels of degree at most nine | No odd zonal kernel in this family works at $0.692$ on the sphere or on the stated positive quadrature rules, even with arbitrary three-dimensional vector assignments. | Section 4 |
| Cross inner products | At the target every violation needs at least six distinct nonzero magnitudes. It also needs positive grouped contributions in each of $(0,0.40)$, $(0.65,0.86)$, $(0.86,0.97)$, $(0.97,1]$ and $(0.70,0.89)$. | Sections 5–6 |
| Measurement axes | Locality holds through $1/\sqrt2$ for five axes on either side, $0.692020$ for six, $0.6920135$ for seven and $0.692007$ for eight. A violation at $0.692$ needs at least nine distinct lines on **each** side. | Section 7, [five-column proof](paper/five.pdf) and [eight-axis proof](paper/weight.pdf) |
| Matrix factorizations | If $M_{ij}=p_iq_j\,e_i\cdot f_j$ for positive weights and unit vectors, a violation at $173/250$ requires $\sum M_{ij}^2/(p_iq_j)<0.1992(\sum_i p_i)(\sum_j q_j)$ in every such factorization. | [Rank paper, Theorem 1.2](paper/rank.pdf) |
| Coefficient weight at $173/250$ | More than $0.5838\%$ of the absolute weight must lie outside the seven largest magnitudes per row, and separately per column. With nine columns each column must carry more than $0.0591\%$ of the absolute weight. The transposed statement holds for nine rows. | [Eight-axis paper, Sections 2 and 5](paper/weight.pdf) |
| First moments | It suffices to control the degree-eleven test on odd signs of spherical polynomials through degree eleven with $0.004<s<0.1$. | [First moments, Theorem 1.1](paper/stationary.pdf) |
| Restricted local models | The degree-eleven score is below $0.691999$ when either low-degree projection has a nontrivial rotational symmetry. The earlier test of 328 fixed responses also allows an unrestricted opposite party. The new unrestricted comparison removes this symmetry hypothesis. | [Symmetry paper](paper/symmetry.pdf) and Sections 8–9 |
| Angular and finite comparisons | The first integer matrix with 77,500 settings per side works at $0.692329$. A symmetric integer matrix with 600,000 settings per side works at $0.69232$. | Section 10 and [transport paper, Theorem 1.1](paper/transport.pdf) |
| Conditional estimate | The all-sign bound is below $0.6923157$. The two new integer matrices violate at $0.692317$ and $0.692316$, respectively. | [Conditional estimate, Sections 4–6](paper/gain.pdf) |
| Earlier matrices | Neither order-three integer file in the [IBB examples](https://github.com/istvanmarton/IBB/tree/2da2732ac90cfa9eb52eeaff92b349fedb9d3daa/Examples) can work at $0.692$. The vector score reported for the 97-by-97 case in [Table 4](https://arxiv.org/abs/2611.22893) exceeds the certified upper bound for the pinned file. | Section 11 |

The original spherical calculation integrates every sector and the filter kills the entire tail above degree 4095 in the odd expansion. The transport example partitions the hemisphere into cells. For its real matrix, extending each sign assignment oddly and constantly on the cells proves the sign bound by integration. For its integer matrix $J$, choose entries within one unit of the cell integrals scaled by $D=10^{24}$. With $N=600000$, the certified bounds are

$$
C(J) \le D\cdot0.692318152+N^2,\qquad
Q(J) \ge D\cdot0.99999825-N^2.
$$

The $N^2$ charges allow simultaneous worst-case errors in **all** entries. The construction covers every sign assignment at the claimed visibility. The certified lower bound on the ratio falls short of $250/173$. It leaves the actual ratio at the target undecided.

## Why five columns are different

Fix the column vectors $y_j$. A sign distribution on the columns works if its expected absolute product with **each** row $a$ is at least $\|\sum_j a_j y_j\|/\sqrt2$. For five columns the cone reduction gives 140 row directions up to reversal. We prescribe the pair moments by $D(x)=x/2+x|x|/8$ at each column inner product $x$. This leaves five four-point moments. Eliminating them reduces feasibility to 477 positive dependences on 26 normals. The two arithmetic paths check the resulting inequalities for all correlation matrices, including singular ones. For at least two rows, the ratio at fixed columns reaches $\sqrt2$ exactly when two column vectors are orthogonal.

Section 5 of the companion gives two results for more than five columns. Sign laws can be joined on the stated tree of overlapping column sets. Independently, a candidate violation at $173/250$ needs a row and a column each with at least four nonzero coefficients and with no coefficient dominating all the others in absolute value. Proposition 5.2 gives a quantitative bound on the amount by which a matrix must leave that class.

## Reproduce

Run `python3 -ESBu violation/verify.py` from this directory for the finite violation. The [standalone guide](violation/README.md) explains the two verification paths and the C++20 compiler requirements. Use `--jobs 4` for four concurrent region checks or `--entry 4190208 4192256` for a single matrix coefficient. The entry query returns `-192398034936` and skips the proof. To rebuild the PDF from the complete archive run `python3 -ESB paper/build.py --paper violation --match` with the same TeX distribution and fonts, or omit `--match` to allow different PDF bytes.

### Earlier papers

From this directory, with Python 3.12, a C++20 compiler with 128-bit integers and a little-endian host, run

```sh
python3 checks/check.py --test-only
python3 checks/verify.py --only sphere
python3 checks/verify.py --only cells
python3 checks/cells.py --size 77500 3 4000
```

The first command is a short test. The second computes the two full moment tables and compares them. The third checks the angular refinement and finite transfer, using the cited cap and small-moment inequalities. The fourth inspects an individual integer entry. Use `python3 checks/verify.py` for all checks from the first paper, including the restricted cases and both IBB files. See the [guide](checks/README.md) for the section names, data and dependencies.

Run `python3 -ESBu spiral/verify.py` to reconstruct both integer tables, evaluate the 433 sign pairs and check the harmonic and sign bounds. Add `--standalone` to omit the estimate that uses the dyadic theorem. Use `--entry 0 1` for a single coefficient and its two unit directions. The [reproduction guide](spiral/README.md) specifies the input files and the scope of the checks.

Run `python3 -ESBu band/verify.py` for the current lower endpoint and the two optimizations over latitude laws. The [reproduction guide](band/README.md) explains the four data files, the two projections through degree 4,095 and the separate tests for the continuous bounds. A complete replay can take hours.

Run `python3 -ESBu gain/verify.py` for the earlier upper endpoint and its two finite examples. To inspect an entry of the larger matrix use `python3 -ESBu gain/cells.py 0 2449999`. The [guide](gain/README.md) gives separate commands for the Legendre and cosine calculations and identifies the inputs taken from earlier proofs.

Run `python3 transport/verify.py` for the transfer between grids and the 600,000-setting example. The [reproduction guide](transport/README.md) lists the inputs and the separate earlier search archive. The new checker uses the Python standard library and does not rerun those prior exhaustive searches. To query one integer entry and the associated directions, use `python3 transport/cells.py 0 599999`.

Run `python3 weight/verify.py` for the seven- and eight-axis constructions and the earlier rank-four and support conditions. Both [projection checks](weight/README.md) use integer arithmetic and include the interpolation costs. A C++20 program and an independent Python replay enumerate 143 nontrivial row types and verify a sum of squares for each test and for positivity of the law. Each calculation charges every remaining coefficient and checks the required margins. The full run uses only Python and the compiler. The Python replay is the slowest part of the polynomial checks.

Run `python3 -ESBu stationary/verify.py` for the first moment restriction. The [two proofs](stationary/README.md) check the polygon maxima, the bounds near the hemisphere and continuous coverage of the large-$s$ range. They run offline and use no saved search tree.

Run `python3 -ESBu sectoral/verify.py` for the five operator comparisons, the sharp cubic branch and the two probability calculations. Both [arithmetic checks](sectoral/README.md) run offline.

Run `python3 cubic/verify.py` for the continuous optimum, finite cubic tests and third angular moments. The [reproduction guide](cubic/README.md) gives the two quadratures and the distinct grids used to check the moving boundary.

Run `python3 symmetry/verify.py` for both checks of the rotational condition. The [guide](symmetry/README.md) explains how the two meshes and the 87 reference records give upper bounds on every meridian, including points between samples. The two small-moment calculations enumerate the polygons directly and verify the infinite spectral tails.

Run `python3 rank/verify.py` for the rank-five bound. The [checker](rank/README.md) recomputes two spherical coefficient tables and verifies a pointwise inequality with two separate angular grids. Both cover every value of the third scalar variable by quadratic maximization.

Run `python3 five/verify.py` separately for the sharp five-column result. It uses just the Python standard library. The two evaluations share the data and reconstruct the row conditions and scalar bounds in different ways.

With pdfLaTeX available, `python3 paper/build.py` checks the archived source and ancillary files against the working copies and compiles the archive in a fresh directory. Use `--match` to require byte equality with the supplied PDF on the same TeX distribution and fonts. Use `--paper five`, `--paper transport`, `--paper weight`, `--paper rank`, `--paper symmetry`, `--paper cubic`, `--paper sectoral`, `--paper gain`, `--paper band`, `--paper stationary` or `--paper spiral` for the other papers. Each source is a single file with an embedded bibliography. No shell escape is used.

## Contributions

For the [finite violation](paper/violation.pdf), Nazeeh Abdul-Hadi directed the change from the restricted local construction to a different approach. OpenAI Codex contributed the derivations, search, software and drafting. Five separate Codex reviews examined the analytic comparisons, both arithmetic paths for the graphs and the finite transfer. They led to clearer one-sided rounding rules, explicit integer bounds, safer handling of malformed inputs and a direct comparison of negative entries. This computer-assisted proof is a preprint for independent human review.

Nazeeh Abdul-Hadi set the research question, scope and verification requirements. OpenAI Codex assisted with the derivations, profile and kernel searches, exact arithmetic, software, literature comparisons and manuscript. Separate Codex reviews examined the integer recurrences, continuum estimates, sign restrictions, finite transfers and Gram matrix proofs. These checks led to clarifications of the error accounting, improved independent evaluations and a corrected default entry query. The companion review checked the orbit counts by Burnside’s lemma, 4,480 row and sign identities, subdivision coverage and both exceptional equality constructions. Another independent review examined the coupling, the shared vector across rotations, the two matrix inequalities and the finite score. It prompted clarifications of the height ordering, measurability and the strict lower endpoint. A fresh review of the seven-axis argument checked the rank, majority and parity calculations, the hypotheses of both projection estimates, all 512 filter multipliers and all grid locations. The eight-axis review independently enumerated all 143 row types, reconstructed the tightest polynomial comparison and tested all collinear signs. It led to explicit margin checks, clearer treatment of repeated labels and comparison of the original compressed input against the uncompressed certificate. The rank study used a first-order identity for maximizing directions. An independent review checked the geometry, the completion of squares, the scalar endpoints, the low-degree moments and a third comparison using convex tangents. It suggested the identity-matrix example in Section 6. For the rotation problem Codex helped develop and check the meridian comparisons and the two covers. Two fresh reviews checked all 148 matrix inequalities, the signs and measures, the polynomial interpolation and the finite construction. The arithmetic review also compared the cut algorithms with exhaustive enumeration on 450 small graphs. The manuscript now identifies the weighted operator and specifies how to assign shared endpoints. Separate reviews of the cubic proof covered the continuous reduction, the interval calculations, the graph certificates and the additional third-moment constraint. The [comparison record](PRIOR.md) credits the earlier cubic results. Fresh reviews of the sectoral proof independently checked the 542 matrices, polygon inequalities, root enclosures, mixture weights and finite-menu argument. They led to exact checks of the eight-row cost, a clearer parameter range and a three-trace feasibility calculation. For the conditional estimate Codex helped derive the angular gain, construct the integer data, implement both proofs and prepare the manuscript. Separate reviews checked the analytic and finite arguments. The arithmetic review caught the missing constant term in the derivative expansion of the first checker. The corrected version checks the second derivative at the pole for each input polynomial. Human review remains necessary.

The [spiral grids paper](paper/spiral.pdf) credits Pokutta for the matrix and the KG3 collaborator for the earlier grid. The independent lower estimate for the ratio uses Singh's singular transform. Four fresh reviews covered the spherical argument, the rank bounds and both arithmetic paths. They led to a corrected Fourier rounding allowance and explicit checks of the sharper unit-vector and potential intervals.

The [Marseille Team Maths data](https://doi.org/10.5281/zenodo.25087810) are used under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Their tangent-field bound, height pairs and setting reduction, Sebastian Pokutta's latitude and dyadic arguments, and the supplied integer examples and signs of Márton, Bene, Diviánszky and Vértesi are credited in the paper. The [audit record](PRIOR.md) describes the precise dependencies and the distinction between published bounds and checks made here.

## How to cite

Nazeeh Abdul-Hadi, *A finite Bell test for the two-qubit Werner state at visibility 173/250*, preprint, December 2026.

Nazeeh Abdul-Hadi, *Spherical sign tests and the two-qubit Werner threshold*, preprint, December 2026.

Nazeeh Abdul-Hadi, *The sharp real Grothendieck inequality for five columns*, preprint, December 2026.

Nazeeh Abdul-Hadi, *Positive transport of spherical sign tests and the Grothendieck constant of order three*, preprint, December 2026.

Nazeeh Abdul-Hadi, *Eight measurement directions and sparse Bell inequalities for the Werner state*, revised preprint, December 2026. The [earlier version](https://github.com/nazeeh111/open-physics/blob/2c0e009974b41b423cdeacbec521f6f1e4a19abe/problems/werner-projective/paper/weight.pdf) covers seven axes.

Nazeeh Abdul-Hadi, *Rank five in the order-three Grothendieck inequality*, preprint, December 2026.

Nazeeh Abdul-Hadi, *Rotational asymmetry of individual responses in the Werner problem*, preprint, December 2026.

Nazeeh Abdul-Hadi, *The optimal cubic Grothendieck kernel on the two-sphere*, preprint, December 2026.

Nazeeh Abdul-Hadi, *Sectoral harmonics and a necessary condition for Werner locality*, preprint, December 2026.

Nazeeh Abdul-Hadi, *Conditional absolute values and a lower bound for the Grothendieck constant of order three*, preprint, December 2026.

Nazeeh Abdul-Hadi, *First moments of maximizing signs for a spherical Bell functional*, preprint, December 2026.

Nazeeh Abdul-Hadi, *A common spherical filter and Gaussian corrections for the two-qubit Werner state*, preprint, December 2026.

Nazeeh Abdul-Hadi, *A 49,152-setting Bell matrix and its harmonic reweightings*, preprint, December 2026.

For a specific version of the data or code, cite the commit of this directory with the corresponding source bundle. The papers are prepared for public review. No journal or arXiv acceptance is claimed.
