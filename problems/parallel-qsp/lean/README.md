# Formal statements for direct parallel factorization

The formalization uses Lean 4.19.0 and [mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The toolchain, package definition and dependency revisions are checked in. From this directory, in a Lean installation with Lake, run

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Acceptance.lean
~~~

The first line is an optional download of precompiled mathlib files. The other two build the library and report the theorem types and axioms. The public interface is [PQSP.lean](PQSP.lean). The dependency check is [Acceptance.lean](Acceptance.lean). All 290 reported declarations use only `propext`, `Classical.choice` and `Quot.sound` in the kernel axiom report.

## What the proofs cover

- [Cluster](PQSP/Cluster.lean) proves the finite midpoint criterion in the [leading constant paper](../paper/loss.pdf#page=26). In the normalized list model `optimal` proves an interval bound for the full amplitude, equalities at the two winning peaks, a bound at arbitrary pairs of tests and a matching lower bound for every balanced split. Repetitions and odd degrees are allowed. The site and product inequalities are hypotheses.

- [Spacing](PQSP/Spacing.lean) proves the arithmetic restriction on two step sizes, the first exceptional value, an equality case at the boundary of the open interval, and auxiliary price and distance estimates. The analytic argument producing the step sizes, the leading constant and the [arithmetic checks](../limits/) are outside the formalization.

- [Probes](PQSP/Probes.lean) proves two lower certificates at arbitrary probes and two resulting optimality tests. The list model uses odd scores of sum zero, odd equal row lengths and nonnegative columns positive at the probes. The remainder proof checks skip and inclusion inequalities and the final price at each reachable remainder. Both optimality theorems require bounds on the two winning factors throughout the interval. The gate inequality and its extension to a list of gates are also proved here. These proofs do not check the JSON files, certify general asymmetric score lattices, or establish the analytic asymptotic results.

- [Ratio](PQSP/Ratio.lean) proves the interval maximum, the exact factor identity and the dynamic programming certificate on arbitrary lists of quadratics satisfying the stated inequality. Each occurrence can go to either factor. The theorem `continuous_optimum` derives a global minimum from the computed bucket bounds. One concrete two-site example proves squared cost three. Giving the same two sites a common score weakens the lower bound to one. The Lean recurrence uses real arithmetic. The Python reader implements it with common integer denominators.

- [Circles](PQSP/Circles.lean) proves 27 finite steps of the unrestricted argument. These include a median assignment for every list with repetitions, the expected cost of two possible poles without independence, and cancellation of all inner boundary terms on a finite tree. The acceptance module also checks general input types and alternating integral counts. The complex analysis, compactness and existence of the signing for the sharp exponent remain written proofs.

- [Heat](PQSP/Heat.lean) proves the optimum for two balanced factors with paired roots. The theorem `continuous_optimum` compares every allocation on the full interval. It assumes a certificate for the middle endpoint gain, a nonnegative excess over unit cost, positive squared heights, and real projections of magnitude at most one half. The two index sets are independent, so a row may take both members of a pair. The 15 statements include the factorization identity and the proof that the continuous maximum is attained at an endpoint. They do not assume that a candidate is optimal. The approximation error and the number of trials are separate rational calculations in the [benchmark](../lift/).

- [Lift](PQSP/Lift.lean) proves 15 results. The main one, `PQSP.Lift.budget_monotone`, proves monotonicity of the squared scale budget on all positive radii for any nonempty finite list of complex roots. The proof includes the derivative formula and a sum of squares. Other declarations cover affine distance formulas, a product bound, a comparison between two assignments and a rule for complementary count cuts. The [rational examples](../lift/) are checked separately in Python. The full analytic signing argument remains a written proof.

- [Angles](PQSP/Angles.lean) proves 13 steps from the [interval-root paper](../paper/angles.pdf). These include the logarithmic probe loss off a chord, the conflict inequalities for a common choice of signs, primitive rounding, the zero mass of a dilation annulus given the finite summation bounds, a telescoping logarithmic estimate and the last-excursion argument. The hypotheses linking these calculations to a polynomial use the written proofs. The analytic upper theorem and the hardness reduction have no Lean proof here.
- [Wave](PQSP/Wave.lean) proves the three-eigenvalue inequality for a continuous function on the interval, the damping inequality, the triangle-free band estimate and the passage from a bound on each term to a bound on a mixture. The limit theorem, the derivation of the finite tests and their integer arithmetic are in the [paper](../paper/waves.pdf) and [verifiers](../tones/).
- [Mesh](PQSP/Mesh.lean) checks the moving interval argument, lower certificates from graph distances, the allocation of integer changes and the last step from centered logarithms to maxima. It also checks several inequalities for signed and mixed expansions of the Gaussian filter. The construction by harmonic averaging and the asymptotic estimates are in the [paper](../paper/mesh.pdf).
- [Packets](PQSP/Packets.lean) checks parts of the count, range and peak arguments and finite implications of the weighted tests. [Lines](PQSP/Lines.lean) checks the parity projection, inequalities for determinant reduction, the two branches of a limiting minimum and an exclusion in the Pell example. The full analytic theorems and numerical readers in the [paper](../paper/packets.pdf) remain outside this formalization.
- [Mismatch](PQSP/Mismatch.lean) checks the two integer drops at a high and a low contact, the local quadratic inequality near the edge of a strip, the correction and neighboring-row estimates, and the finite inequalities for projected sample tests. The interval lemmas and comparison at powers 2983 and 2985 use the [nine-root enclosures](../checks/nine/). The analytic construction of the line and the rounding theorem are in the [paper](../paper/mismatch.pdf). They are outside this formalization.
- [Powers](PQSP/Powers.lean) gives the integer restriction for a supplied row of the inverse operator, the cancellation and lower bound for alternating sums, and the two-boundary comparison. It also checks how the two error terms give the square-root rate, an elementary signed lower bound and a sufficient trial ceiling.
- [Prices](PQSP/Prices.lean) checks the signed dual inequality, the treatment of the largest frequency, a geometric-sum identity, the signed price calculation and trial inequalities at powers 13 and 15. The last theorem needs control of the probability at index six for power five. The bound on the total probability alone would be too weak.
- [Spread](PQSP/Spread.lean) checks the quadratic penalty for a shift spread equally over several sites, the total, individual load and sign inequalities, integer rounding choices, the first-moment sign and the final parameter calculation.
- [Bands](PQSP/Bands.lean) treats the weighted penalty and marker sums. The two endpoint changes turn a set of explicit inequalities into the exponent $5/6$, with errors. The analytic comparison estimates are hypotheses.
- [Orbit](PQSP/Orbit.lean) turns an overlapping chain and a disjoint chain of the same length and advance into a bound for every whole number of periods. It also checks the cubic bound for the intervals at repeated Chebyshev roots. The radius enclosures use [independent code](../orbits/).

These are finite steps in the [Chebyshev](../paper/powers.pdf) and [interval count](../paper/spread.pdf) arguments. The hypotheses of each Lean declaration identify the inputs still supplied by the paper. No formal claim is made here for the continuous kernel, the full multiscale construction, the positive word decomposition or any benchmark file.

## Reading the statements

The real polynomial has natural degree $2D$. It is nonnegative at **all** real arguments and bounded by one on the interval. The upper theorems include inputs with norm less than one, and produce complex polynomials with the exact real-axis identity. A product bound holds at independently chosen points of the interval, one per thread. Taking a maximizing point on each thread gives the product of sup norms. For the lower bounds, the proof constructs a normalized real input and chooses endpoints after seeing the proposed factorization.

| Declaration in `PQSP` | Scope |
| --- | --- |
| `quadratic_upper` | All positive $D$. Both degrees at most $M=\lceil D/2\rceil$, product at most $400 M^2$. |
| `two_thread_lower` | Every $D=r+1$ with positive $r$. All legal complex factorizations cost at least $\sqrt D$ on the constructed input. |
| `uniform_upper` | Positive $D,k$. Set $M=\lceil D/k\rceil$ and $u=\min(k,D)$. Product at most $[e^2(40M)^{122472}]^{u-1}$. |
| `uniform_lower` | $D,k\ge2$. The constructed input forces the 32nd power of the product to be at least $(1+D/u)^u$. |
| `two_thread_upper` | Separate two-thread proof using the moment construction, also covering constants. |
| `serial_notch_lower` | For every finite exact single-copy expansion of the notch family, even allowing degree twice the charged depth, weighted amplitude exceeds $347/200$. |
| `sum_free_mass` | The probability bound for a sum-free set of positive differences used in the unlimited-degree signed comparison. |

The second paper adds the following declarations.

| Declaration in `PQSP` | Scope |
| --- | --- |
| `Profile.flatten` | The envelope and rounding argument for a real profile with the stated distance and mesh hypotheses. |
| `Six.obstruction` | A normalized degree-12 polynomial forces cost greater than eight for all admissible complex factorizations. |
| `Six.location` and `Six.two_type_bound` | At that degree two normalized distance types always admit a split of cost at most eight. The last example in the acceptance file connects the two statements. |
| `Clearance.separated_cost` | A nonempty even list of diameter at most $L$, mutual distances at least $4r>0$, and an arbitrary test set at distance at least $r$ admits a simultaneous bound $4L/r$ times the whole-product norm. |
| `Profile.radial` | An envelope with variable error $1+t-L(t)$ and a common orientation at the deepest point. |
| `Join.sample` and `Join.coverage` | A product bound for independent halves and the lower endpoint and relative guarantee implied by complete coverage, including loose incumbent enclosures. |
| `Joint.lower` and `Joint.expansion` | A dual inequality over every exact finite mixture in the depth-two model and the matching polynomial expansion. Prices $(1,1)$ give amplitude and $(\sqrt3,\sqrt2)$ give the square root of weighted cost. |

The [third paper](../paper/quantitative.pdf) adds four declarations in [Margins](PQSP/Margins.lean). The variable $k$ in the inequalities is the real-valued cardinality of the finite bin type.

| Declaration in `PQSP.Margins` | Scope |
| --- | --- |
| `independent` | Converts a pairwise crossing inequality with a common saving into a bound on the sum over independent probes. |
| `start` | Chooses zero-sum offsets simultaneously on a nonempty finite probe set. |
| `reserve` | Chooses one bin with the prescribed margin for every future probe on one side, including an infinite set. |
| `traverse` | One choice of that bin works throughout a closed depth interval. Other coordinates increase at rates between one and three, and the total stays zero. |

The crossing bound, available rates and room for the interval are hypotheses. These statements check the combinatorial part of Section 7. The analytic selection, endpoint estimates, growth with the number of locations and optimization theorems remain outside Lean.

The [fourth paper](../paper/energy.pdf) adds four checks in [Contacts](PQSP/Contacts.lean). The first three start from local minimality for a symmetric bilinear form. They include the diagonal penalty in the form.

| Declaration in `PQSP.Contacts` | Scope |
| --- | --- |
| `transfer` | Bound on the difference of two derivatives from testing moves of size two in both directions. |
| `free` | Equality of derivatives when all real transfers are allowed. |
| `flip` | The one-sided bound from flipping one base sign and sending the compensating load to a contact. |
| `round` | Prescribed parities and total, prefix errors below two, individual errors below four, and bounded weighted sums in each class. |

This part does not formalize the measure construction, the analytic maximum principle, the angular count bound, or the formulas for quartic filters.

The [fifth paper](../paper/stability.pdf) adds five checks in [RingPrice](PQSP/RingPrice.lean). They cover the finite inequalities behind the comparison of two evaluation tests.

| Declaration in `PQSP.RingPrice` | What it proves |
| --- | --- |
| `one_bin` | Clipping each ratio still gives a lower test for one bin of bounded size. |
| `all_bins` | Multiplying the clipped tests gives a global lower bound for any assignment satisfying the cap. |
| `free_count` | At most $pH$ objects lie in bins that contain one of $p$ exceptions, for capacity $H$. |
| `sorted` | A sorted prefix bounds every eligible selection from below, even if some earlier scores are negative. |
| `combine` | Adding two lists in opposite order does not increase the larger spread. |

These statements assume the specified bin tests or order inequalities. They do not formalize the analytic estimates, the implementation of directed arithmetic, or the general stability and approximation theorems.

The [sixth paper](../paper/windows.pdf) adds nine checks in [Arms](PQSP/Arms.lean) and [Reflection](PQSP/Reflection.lean).

| Declaration | What it proves |
| --- | --- |
| `Arms.site` and `Arms.separate` | A bound on the remaining log length and the inconsistency of a large range with the same-end estimate. |
| `Arms.changed`, `Arms.lower` and `Arms.opposite` | Upper and lower inequalities after a change at one end, including additive errors. |
| `Arms.exchange` | Given the two range estimates, one choice costs at most $11/13$ plus six times the error. The last example in `Acceptance.lean` checks why these inequalities alone do not yield $5/6$. |
| `Reflection.reflected` and `Reflection.both` | The exact product identity for a reflected evaluation and the two-sided bound for its signed logarithmic sum. |
| `Reflection.integer_band` | Enlarging the interval by the sum of the individual coefficient errors preserves every eligible signed sum. |

These proofs start with explicit inequalities on the inputs. The analytic estimates that supply them, the tree rounding argument and the numerical checkers remain outside this formalization.

For $D \ge k$ the two uniform statements give the same order in the logarithm. For $D<k$ use $D/2\le k\log(1+D/k)\le D$ and $M=1$. The numerical exponent in the formal uniform upper bound is deliberately loose.

## Proof map

- [Peel](PQSP/Peel.lean) and [Bridge](PQSP/Bridge.lean) reduce whole-line nonnegativity to quadratics by the fundamental theorem of algebra. The helper hypothesis `HasRoots` is discharged by `Complex.exists_root` at the public entry point.
- [Volume](PQSP/Volume.lean), [Fractions](PQSP/Fractions.lean) and [Cross](PQSP/Cross.lean) bound the interaction between two bins in an exact maximum of the product of within-bin distances. [Inflate](PQSP/Inflate.lean), [Enlarge](PQSP/Enlarge.lean), [Ranks](PQSP/Ranks.lean) and [Omit](PQSP/Omit.lean) control products omitting one root. [PeakBound](PQSP/PeakBound.lean), [Closure](PQSP/Closure.lean), [Pad](PQSP/Pad.lean) and [Quadratic](PQSP/Quadratic.lean) combine the estimates, remove separation hypotheses and treat odd degree.
- [Pivot](PQSP/Pivot.lean), [Tree](PQSP/Tree.lean), [Discrepancy](PQSP/Discrepancy.lean) and [Partition](PQSP/Partition.lean) round a prescribed split on a tree after lifting to the disk. [Balanced](PQSP/Balanced.lean) and [General](PQSP/General.lean) iterate the construction.
- [Family](PQSP/Family.lean), [Multiplicity](PQSP/Multiplicity.lean), [Obstruction](PQSP/Obstruction.lean) and [UniformLower](PQSP/UniformLower.lean) build the obstruction for all legal factorizations. In particular, they do not assume the competitor uses our proposed root grouping.
- [Moments](PQSP/Moments.lean), [Serial](PQSP/Serial.lean) and [Notch](PQSP/Notch.lean) check the rational odd-moment functional and the lower bound on any finite expansion with a free constant. The finite mixture may use arbitrary real contractions of degree at most twice the query charge.
- [SumFree](PQSP/SumFree.lean) proves the auxiliary graph inequality.

- [Profile](PQSP/Profile.lean) starts from the analytic distance bound and constructs a Lipschitz approximation with sign choices on a mesh. [Six](PQSP/Six.lean) and [TwoSites](PQSP/TwoSites.lean) prove the strict finite separation.
- [Clearance](PQSP/Clearance.lean) uses Schwarz's lemma on a complex logarithm, inversion about a pole to include infinity, and the earlier swap inequality. Its list separation assumption is stronger than the hypotheses of the paper's full bound for roots away from the interval.

- [Join](PQSP/Join.lean) proves the implications of the checked inequalities. The formalization assumes the supplied lower samples and continuous enclosures. Enumeration, the search heuristic, the root finder and file parsing are outside that statement.
- [Joint](PQSP/Joint.lean) uses an evaluation functional on odd parts at five rational points. It allows serial degree up to twice the integer depth. The algebraic identity uses the degree-three atom at depth two in the relaxed model.

The [second paper](../paper/endpoints.pdf) also requires signed selections, limiting profiles, close-pair compression and asymptotic norm estimates. These steps have analytic proofs and remain outside the formalization.

The formal proofs are independent of the benchmark files. They do not certify the bit complexity of the algorithms, the general $k$ exchange constant, the sharp two-type equivalent, the full signed dictionary analysis, the numerical certificates or the circuit and resource model. See the [paper](../paper/direct.pdf) and the [executable checks](../software/README.md) for those arguments.
