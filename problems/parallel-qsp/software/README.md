# Finding and certifying direct factorizations

Run the commands here from `problems/parallel-qsp/software/`. The programs use the Python standard library. The recorded run used CPython 3.12.16. Optimization mode is supported. All acceptance tests raise exceptions on failure.

## Choose a method

- For a zero at one end and the remaining roots near the midpoint, see [the finite product test](../limits/). The programs `profile_samples.py` and `profile_verify.py` independently check the stated progression family. The latter uses a simpler sufficient condition for the two maxima at one.

- For nonreal sites with two interior peaks, see [the two-probe certificate](../probes/). It can prove the optimum when a single count constraint or one multiplier misses it. A check of the winning rows on the full interval is essential.

- For two factors with $1+a^2+h\ge 4a^2+2|a|$ at every quadratic $(x-a)^2+h$, try [endpoint ratios](../ratios/). The program `ratio_split.py` combines equal integer scores. Its independent reader certifies the best cost bracket by exact arithmetic. The scores may be arbitrary.
- For two factors and rational projections and squared heights, the [lift method](../lift/) tries two sorts before branching on counts. It proves exact minimizing allocations on 16 heat filters including one with 2,046 different quadratic factors. The independent reader can also check a sufficient geometric condition for the sharp exponent. Use `--exact` for an optimality claim. The [small window](../lift/other/window.json) exercises interior maxima and resumption.

- For rational real roots just inside both endpoints, try the [slope method](../edges/) when the positive and negative slope totals cancel. It returns a certified bracket for the minimum product of norms and distinguishes slope and norm optimality. Use `--exact` for the latter. A second checker enumerates the two eight-root examples without using a logarithm.
- For two full bins with three groups of roots, try the [short optimality test](../packets/). The verifier uses the original positions within each group. Require `--exact` to certify the proposed assignment. For more bins, the same guide describes the constructive bound for groups near the two ends.
- For arbitrary roots or several threads, use the general solver below.
- For an even response with a sharp maximum at zero and simple quartets off the axes, try the [reflected-pair optimizer](../reflection/). Its reader can certify an exact minimizing split even when the excess in squared cost is smaller than machine precision.
- For repeated quadratics given by large multiplicities, use the [count search](../countcuts/).
- Use the [finite marker certificates](../markers/) to check the geometric hypothesis of the interval count bound. For the large-order limit of Chebyshev filters, see [the interval chains](../orbits/) and run `python3 -BO marker_orbit_check.py ../orbits/chebyshev.json --e`. Both checks concern the input geometry.
- For any Chebyshev order from 2 to 192, use [the prescribed degree search](../mismatch/). An input `[m,p,d]` specifies the order, power and degree difference. For example, `python3 -BO degree_check.py ../mismatch/direct/9-2985-1.json ../mismatch/direct/9-2985-1.proof.json` checks optimality. This reader recomputes every exclusion from the empty list. It can take exponential time. For several prescribed degrees use the angular constructor and the separate continuous bound reader.
- For an even Chebyshev order with repeated roots, read the [power example](../powers/). Try `python3 -BO cheb_power_check.py ../powers/t4-17.json ../powers/t4-17.proof.json`. An input such as `[4,17]` is an order and power only in this specialized tool.

## Solve an input

Give the power coefficients in increasing degree as a JSON array. Use integers and strings such as `"5/8"`. Numeric JSON decimals are rejected. The leading coefficient must be positive, the degree even and all real roots of even multiplicity. Constant positive inputs are allowed. The solver keeps the original scale. It reports the squared cost after normalizing the input by its interval maximum.

This example uses \(T_4^2\) at three threads. Cap two allows a genuinely uneven allocation.

~~~sh
mkdir example
printf '%s\n' '[1,0,-16,0,80,0,-128,0,64]' > example/T4.json
python3 -BO solve.py example/T4.json example/proof.json -k 3 --nodes 2
python3 -BO solve.py example/T4.json example/proof.json -k 3 --resume --nodes -1
python3 -BO verify.py example/proof.json --input example/T4.json --threads 3 --complete --winner --exact
~~~

The final squared cost is \(17+12\sqrt 2\). A winning allocation uses loads \(2,2,0\). For each root object the output index starts at zero. Read the layers in order and expand each upper center with its multiplicity, halving the multiplicity at real centers. An index represents the unique algebraic root in the certified disk. A thread polynomial is the product of its monic linear factors. To reproduce the raw polynomial, multiply any one thread by the square root of the original leading coefficient. For the normalized version also divide that thread by the square root of the raw interval norm.

- `--nodes` limits additional search nodes, with 100,000 as the default and −1 for unrestricted search. The first-use order of bin labels removes permutation symmetry. The search never forces balanced loads. It writes a checkpoint every 10,000 nodes and on return. Resume validates the external polynomial, thread count, incumbent and previous pruning instructions before reconstructing the frontier. It uses the stored tolerance and seed.
- `--cover` first tries a subset proof for a nearly common peak when all bins must be full. If the screening set is too large it falls back to the usual search. A cover attempt runs as a unit. `--nodes` applies to the subsequent depth-first search.
- `--bits` sets the initial root precision, default 128. `--accuracy` sets the relative bit tolerance on each squared norm, default 36. `--gap` sets the target relative gap in the squared objective, default 24. Try more precision with a fresh output when enclosures cannot decide a comparison. If the fast root proposals fail, a dyadic subdivision uses integer Taylor tests to exclude empty cells and certify simple roots after squarefree decomposition. It increases precision as needed. Finite precision norm or optimization checks can still fail. A failed run proves no bound.
- `--complete` requires a global relative guarantee. `--winner` additionally requires the checker to establish an exact minimizing partition, allowing ties. Use both to demand both checks. `--exact` prints rational interval endpoints. Other displayed decimal values in the single-input commands are rounded for readability.

The checker in `verify.py` imports no search or root-finding code. Its statuses have different meanings.

| Status | Checked claim |
| --- | --- |
| `partial` | Feasible witness and valid cuts so far. The global lower bound is one. |
| `universal` | Comparison with the full polynomial proves the requested tolerance even if some branches are unvisited. |
| `covered` | The cut instructions cover the entire search tree. |
| `subset-cover` | All complete bin subsets were screened and the remaining covers bounded by a dynamic program. |

For every complete result the witness's squared cost divided by the optimal squared cost is at most \(1+2^{-\mathrm{gap}}\). A normalized numerical interval may be wider because the common whole norm is also enclosed. An exact winner flag concerns the allocation, even when the value is irrational. The proof uses a common maximum, direct comparisons with symmetry checks, or the algebraic separation bound. The program can find a winning allocation without being able to prove that stronger flag.

## Refine through a nonsymmetric tie

Here $R$ is the square of the monic polynomial with roots $-1,-3/5,1$. Two splits give the same unnormalized product of norms $8/5$. The third gives $32/5$.

~~~sh
printf '%s\n' '["9/25","6/5","7/25","-12/5","-41/25","6/5",1]' > example/tie.json
python3 -BO winner.py example/tie.json example/winner.json --nodes -1
python3 -BO verify.py example/winner.json --input example/tie.json --threads 2 --winner --complete
~~~

The program doubles the relative precision starting at 16 bits. In this example the algebraic separation bound proves a winner after 31 bits. It first checks that the real disks contain the identified rational roots by exact substitution. For general roots the degree of a common number field bounds the precision needed to rule out a smaller distinct cost. This last bound can be enormous. The checker calculates the threshold, without constructing such a field.

The default `--max-gap 256` limits precision and `--nodes 100000` limits additional search nodes. A budget exit with code 2 leaves a checked proof or partial transcript. Reuse the command with `--resume` and a larger budget. A precision change starts a fresh search. During a given stage the frontier can be restored. Root and norm precision, integer sizes, memory, the recursion limit and run time still constrain the implementation. Large internal integers above 2,000 bits use the single-key JSON object `{"$pqsp_hex":"0x…"}` with a canonical signed hexadecimal value. Use `verify.read` to decode them. External coefficient arrays should use integers or rational strings within the parser's digit limit.

## Reuse evaluation points across all two-thread allocations

[The half-product solver](join.py) takes the same rational coefficients as `solve.py`. Start with an even Taylor polynomial for the cosine of four times the signal and square it. Run three cuts, resume from that checkpoint and demand a minimizing allocation.

~~~sh
mkdir -p example
python3 -BO -c 'from cases import transform; import json; print(json.dumps(list(map(str,transform("cos",16,2,4)))))' > example/cos16.json
python3 -BO join.py example/cos16.json example/cos16-proof.json --sample 1024 --steps 3
python3 -BO join.py example/cos16.json example/cos16-proof.json --resume
python3 -BO join_check.py example/cos16-proof.json --input example/cos16.json --complete --winner
~~~

The proof contains a feasible allocation and pairs of real points. At each pair, evaluating the first squared product at one point and its complement at the other yields a lower bound. The producer separates the even and odd indices of the root list and computes their partial products. The [checker](join_check.py) splits the same list into two consecutive halves, recomputes the bounds with unrounded integer numerators and checks the survivors in the opposite order. In the example nine pairs cover the comparison over 6,435 possible partitions up to bin exchange.

- `--steps` counts additional pairs. The default −1 works to completion. The producer saves after each 16 additional pairs and on normal return. Resume checks the external polynomial, proof and incumbent, then rebuilds the surviving sets. A fresh job requires a new filename.
- `--complete` rejects an unresolved search. Completion permits a relative tolerance of `1 + 2^(-gap)` in squared cost, with `--gap 24` the default. `--winner` additionally requires evidence that the returned allocation actually attains the minimum. The numerical value of the optimum can still be enclosed in an interval. The checker prints rational endpoints. See the [search and resource results](../joins/README.md) for the status of every case.
- `--sample` sets the size of a random starting pool, with default 256. `--reserves` adds reversible lists and deeper swaps when creating a new job with two threads in either `solve.py` or `join.py`. See the [proposal comparisons](../reserves/README.md). An extra proposal is a possible starting allocation and carries no automatic guarantee of optimality.
- This method requires at least two root occurrences. Above 30 occurrences both programs require `--large`. The bit sets can take one bit per legal partition in addition to the two lists of partial products and the sorting space. The paper's range-tree complexity for a fixed number of pairs concerns another implementation. Inputs which put the thresholds too close together can require a fresh run with larger `--bits` and `--accuracy`.

## Get a guaranteed construction without searching for the minimum

~~~sh
python3 -BO vandermonde.py example/T4.json example/exchange -k 3
python3 -BO exchange_check.py example/exchange/roots.json example/exchange/allocation.json --input example/T4.json --threads 3
~~~

The producer rounds the roots to distinct rational points, pads to equal sizes, then swaps two points whenever this more than doubles the product of within-bin Vandermonde magnitudes. The checker uses the original disks, tests the displacement limits, repeats each strict improvement by canceling unchanged pairs, tries all remaining swaps, removes the padding and encloses the original factor norms. This is the polynomial-cost construction in the paper. The two-file proof concerns a feasible partition and its stopping condition. It does not certify minimization. For the separate harmonic-moment algorithm see `construct.py` and the `tree` baseline in the main solver.

## Approximate the optimum with a guaranteed ratio

The approximation error $\varepsilon$ is relative to the minimum **squared** cost. It is independent of the measurement error in a trace estimate.

For arbitrary roots at $2\le k\le D$, reuse the root disks from a complete or partial solve. Narrow disks are required for small tolerances.

~~~sh
python3 -BO sweep.py example/proof.json example/sweep.json --epsilon 1/4
python3 -BO sweep_check.py example/proof.json example/sweep.json --input example/T4.json --threads 3 --epsilon 1/4
~~~

The two passes order roots by real part, keeping exact loads and representative contributions to the remaining probes. Compatible forward and reverse paths cover all legal allocations. The producer proposes rounded logarithms using `Decimal`. The checker encloses each entry using integers and a series remainder, verifies every transition and computes the minimum path score in reverse order. It also checks the continuous witness norms. The `bounds` interval encloses the optimum with upper-to-lower ratio at most $1+\varepsilon$. The `achieved` interval encloses the selected allocation. Approximation does not establish exact optimality. Pass all three optional binding arguments as above.

The quasipolynomial bound at fixed thread count includes a polynomial-time root isolation option. The reference code also asks for tight continuous certificates. The time bound excludes that optional step. State counts and memory can be large even at moderate degree.

For the endpoint family give ratios $r_i$ in $[3/5,5/3]$. The solver constructs $Q_r(x)=(1+r)(x^2+3)/8+(r-1)x/2$ and $R=\prod_i Q_{r_i}/\max(1,\prod_i r_i)$. Each index selects an entire quadratic. At fixed $k$, rounding log ratios and tracking integer totals gives a fully polynomial scheme.

~~~sh
python3 -BO endpoint.py ../approximations/ratios.json example/endpoints -k 2 --epsilon 1/100
python3 -BO endpoint_check.py ../approximations/ratios.json example/endpoints/proof.json --threads 2 --epsilon 1/100 --polynomial ../approximations/ratio-polynomial.json
python3 -BOu approx_examples.py
~~~

The degree-188 example has optimum $K_2^2=129/128$ by parity of the exponent sums. The two-thread solver uses bit sets. The checker uses explicit sets and reconstructs the polynomial. At larger widths the producer identifies permutations of equal profiles and the checker works with labeled bins. `approx_examples.py` verifies five sweeps against exact optima and the endpoint example. To regenerate use `python3 -BOu approx_examples.py example/approximations --write`. Existing case files are checked on rerun. An individual sweep runs in memory.

## Use multiplicities directly

For a product of repeated quadratics give rows `[a,h,m]` representing `((x-a)^2+h)^m`. The rational `h` is the squared imaginary part, so `h=0` represents a real root of multiplicity `2m`. Combine equal types in advance. All denominators and all powers are checked with integers. The two files in this example specify 120 objects, including 17 copies of a nonreal conjugate pair.

~~~sh
python3 -BO profiles.py ../profiles/repeated.types.json example/repeated.json -k 2 --gap 24
python3 -BO profiles_check.py ../profiles/repeated.types.json example/repeated.json --threads 2 --gap 24 --winner
python3 -BO profile_batch.py
~~~

The columns in `allocation` give one count per input row. The primitive factor for each copy is `x-a-i sqrt(h)`, with the same optional conjugation and scale rules as above. Give `--polynomial` to the checker to also bind the data to a separate power-basis polynomial with positive leading coefficient. The checker builds that polynomial by convolution and compares the monic parts.

For each possible bin a point sample supplies a lower price. A dynamic program minimizes the product over all admissible loads, including empty bins. Midpoint averaging removes distinct columns of the same parity with no increase in true cost. The checker independently encloses the chosen bins and the full polynomial by testing signs of the reduced derivative on intervals. It uses the two cheapest inequivalent sample signatures, a common maximum or an algebraic separation test to prove exact optimality where possible. Without `--winner`, check the exact-winner flag before claiming more than a relative interval of factor `1+2^-gap` on the squared optimum.

The five examples in [profiles](../profiles/) cover slack, an optimum far from proportional counts, complex roots, high multiplicities and thirty threads. Regenerate with `python3 -BOu profile_batch.py example/profiles --write`. Individual instances run in memory. The CLI emits one explicit column per thread even above the degree. The complexity theorem instead compresses excess empty columns to a multiplicity. Use the checker’s `--exact` for rational endpoints instead of rounded outward decimal output. For very large integers the exact printer uses hexadecimal numerator and denominator. The state count can be large when there are many distinct types. The implementation uses the elementary dynamic program from the paper, with dyadic samples in place of a logarithm oracle. It does not implement the general integer cone algorithm.

## Check very large multiplicities without expanding the polynomial

For two threads, [countcuts.py](countcuts.py) searches boxes of multiplicities. Its [reader](countcuts_check.py) independently checks the tree with integer logarithm bounds, continuous norm estimates and capacity tests. The [instructions and evidence](../countcuts/) include an interrupted run, checks against six earlier optima, and a degree-$6(10^{18}+1)$ example with an exact minimizing allocation in 11 instructions. For more than two threads use the preceding multiplicity solver.

## Solve filters whose roots lie on a circle in the transformed variable

See [the example and file format](../rings/) for the inputs and cost model. [ring.py](ring.py) proposes a split from ordered ratios, using floating point only for proposals. [ring_check.py](ring_check.py) checks it independently using rational enclosures. The proof contains indices, so the checker can reconstruct the exact factors without expanding a high power.

~~~sh
python3 -BO ring_check.py ../rings/u2-k2-m4096-r2.json ../rings/u2-k2-m4096-r2.proof.json --bits 96
python3 -BO ../checks/rings/replay.py
python3 -BOu ring_batch.py ../rings --regenerate
~~~

For small even controls, [basis.py](basis.py) can solve the signed comparison with `adaptive=True`. It starts from a triangular list with one word per Laurent degree. The simplex ranks candidate entries by estimated improvement. Full separation still tests whether any admissible word violates the dual. The independent [checker](basis_check.py) expands the primal in power coordinates and checks the dual against every admissible word. The adaptive loop stops with an error after 30,000 iterations if no certificate has been found. No optimality claim follows in that case.

After changing the polynomial, `reprice` can reuse a verified support and dual for the same objective, width and cap. It solves for the new coefficients exactly and verifies all constraints again. When consistency, independence or signs fail, the batch tries a new solve. A failed certificate check always stops the comparison.

## Solve an even quartic in a Chebyshev signal

For `[m,A,B,C]`, [quartic.py](quartic.py) finds exact direct factors and both optimal signed costs at degree cap $m$ for the normalized response $A T_m^4+B T_m^2+C$. The [separate checker](quartic_check.py) validates rational enclosures by squaring. The [filter guide](../quartic/) explains the symbolic factors, input restrictions, verified resume and the resource model. Run `python3 -BOu quartic_batch.py ../quartic` to replay the thirteen records. The proof uses the closed forms of Section 8 of the [fourth paper](../paper/energy.pdf). The conditional energy search of Section 5.1 is a separate complexity argument.

## Compile a direct allocation into rational gates

~~~sh
python3 -BO export.py example/proof.json example/responses.json
python3 -BO synthesize.py example/responses.json example/gates.json
python3 -BO rotations.py example/T4.json example/responses.json example/gates.json --threads 3
~~~

The exchange construction's `roots.json` is also a valid input to `export.py`. The export chooses conjugate orientations, replaces the algebraic roots by rational centers and normalizes each factor. Coefficients are pairs of rational strings for the real and imaginary parts. `responses.py` tests both halves of the continuous interval and checks the coefficient residual by convolution. The reported benchmark error uses this residual even if a separate substitution bound is smaller.

Each gate tuple `[a,b,c,d,q]` represents an exact special unitary with first column \((a+ib,c+id)^\top/q\) and second column \((-c+id,a-ib)^\top/q\). Start in the first basis vector. Apply the listed gates in time order with a selector immediately before every gate after the first. For parity of degree \(m\), use \(m\) selectors \(\mathrm{diag}(W,W^\dagger)\). For mixed parity, use \(m\) of \(\mathrm{diag}(W,I)\) then \(m\) of \(\mathrm{diag}(I,W^\dagger)\). The checker reconstructs signed Laurent coefficients, including negative frequencies. It checks unitarity and bounds the response difference over the whole unit circle. A user-supplied gate sequence can pass unitarity with large response error. Inspect the reported error. The suite also requires each response error below \(2^{-70}\).

The query model assumes a Hermitian involutory block encoding \(U\) of the state, signal projection \(\Pi\), and \(W=(2\Pi-I)U\). Both the selector and the signal projection must succeed. A failure contributes a zero on that run. See the paper for the cycle test, the recovery scale and the sharp distinction between statistical error and deterministic bias. These gates describe ideal selectors and exact rational rotations. No native hardware operation, noise model or measured runtime is inferred.

## Check root coverage and filter comparisons

Three verifiers serve different purposes.

- [Mesh selection](../meshes/) gives an optimal spacing interval for each allowed sublist size. The input remains the full polynomial. Use the allocation optimizer to minimize the product of the factor norms.
- [Gaussian weighting](../combs/) certifies the factor identity, the continuous maxima, the best signed price and an interval for the best mixed price. The integer trial prescription is settled in all 21 saved cases at both sampling tolerances.
- [Cosine filtering](../tones/) certifies a direct product with controlled trace error. It gives lower bounds against biased mixtures, upper bounds from two feasible signed expansions and a separate replay at the largest frequency. The gaps between the lower and upper bounds are not claimed to vanish.

The batch commands below recheck saved files. To produce new cases, pass a fresh output directory and add `--build` to the corresponding batch command. The linked guides give single-input examples.

## Reproduce the study

~~~sh
python3 -BOm unittest -v
python3 -BOu mesh_batch.py ../meshes
python3 -BOu comb_batch.py ../combs
python3 -BOu tone_batch.py ../tones
python3 -BO ../tones/replay.py
python3 -BO figures_mesh_wave.py mesh --check ../paper/mesh.tex
python3 -BO figures_mesh_wave.py waves --check ../paper/waves.tex
python3 -BO amplification.py
python3 -BO notch.py
python3 -BO mixed.py
python3 -BO ../checks/cubic/replay.py
python3 -BO extremal.py 1 23 2 --bits 60
python3 -BOu replay.py
python3 -BOu vandermonde.py ../results ../exchanges --batch
python3 -BO tables.py
~~~

`replay.py` checks 22 exact winners, the sampled allocations, the two deterministic basis constructions, 88 full word-dictionary optimizations and 66 spectral tests. It also verifies every supplied gate sequence and compares the recomputed CSV bytes. `tables.py` checks the table source in the manuscript against the CSVs and verifies several reported comparisons. No network or external solver is required.

For a fresh generation, run the following in a new output directory. Repeating the first command resumes verified cases. Each direct problem and dictionary setting is stored separately. The subset screen and an individual simplex run restart at their own beginning if interrupted before their first save. The last command builds a separate directory for the Vandermonde comparisons.

~~~sh
python3 -BOu bench.py example/rebuilt
python3 -BOu replay.py example/rebuilt --write
diff -qr ../results example/rebuilt
python3 -BOu vandermonde.py example/rebuilt example/moves --batch --write
diff -qr ../exchanges example/moves
~~~

A single case can be generated with `bench.py example/single --only amplify-6-2-0`. The complete sweep can be slow. The largest dictionary contains 885,818 packable words, and the subset checker visits all 735,471 eight-element subsets of 24 objects. The software makes no polynomial-time claim for the optimizer, simplex method or gate search. This implementation takes rational input. The paper also describes a finite minimization for exact real-algebraic input and a terminating precision criterion for rational data with unbounded resources.

## Independent checks of comparisons without degree cutoffs

The finite linear programs as a group certify only their stated caps. Separate mathematical arguments cover unlimited degrees for specific inputs. The following programs check the required numerical steps.

- `amplification.py` verifies the signed and weighted cubic expansion and the inequalities for all 107 words through minimum peak degree five. The sum-free argument handles higher degrees. `../checks/cubic/replay.py` reconstructs the Z-Factor evidence and requires rejection of a mutated amplitude.
- `notch.py` checks two dual bounds by a finite tree of commuting averages, evaluates the exact primal expansions, and verifies the moment inequalities for every charged degree in the serial comparison. Combining the two methods is a different optimization.
- `mixed.py` verifies the two finite mixture bounds in Section 9.6 with rational arithmetic. For the two settings it checks rational involutions, trigonometric estimates, the means at three explicit rank-two states and the allowed bias. The comparison permits all bounded serial polynomials of degree up to twice the charge minus two and all squared Chebyshev words on any permitted width. The general proof of the inequalities between the probes is in the paper.

## How to read the files

- `../results/NAME.json` is the algebraic allocation proof or, for an in-progress local run, its resumable prefix. Root proposals use `algebra.py`. Integer disk tests in the checker use a separate binomial translation. The norm producer in `norms.py` uses Bernstein subdivision. The verifier bounds local power coefficients at dyadic midpoints and tests lower samples. The generators in `search.py` and `cover.py` supply pruning instructions. The independent assignment and cover checks are in `verify.py`.
- `../results/NAME.lp.json` contains a descending Appendix E expansion and four linear-program certificates. Labels `H-0` and `H-1` mean unweighted and depth-weighted prices at peak degree budget \(H\). `basis.py` and `pricing.py` generate columns. `basis_check.py` checks primal identities in the ordinary power basis and tests the dual on every feasible multiset, including terms above the input degree that cancel. The word with no letters is constant one. The weighted objective uses prices rounded down at 24 fractional bits and the feasible expansion is priced upward at 40 bits. The resulting interval encloses the true optimum.
- `../results/responses/` holds the rational filter polynomials. `../results/circuits/` holds the actual rotation lists. `../exchanges/` contains the separate root-swap histories and costs.
- `../results/costs.csv` reports \(K^2\) after normalizing the input. The baselines are sorted blocks, cyclic allocation, harmonic rounding, a grid-ranked sample, a local exchange search and the certified sample pool. The pool witness is within a relative \(2^{-24}\) in squared cost of the best of 1,024 balanced shuffles including possible repeats. The local exchanges in `search.py` use estimated peak norms. The Vandermonde exchanges in `../exchanges/exchange.csv` have a different objective and guarantee.
- `direct_A` is for the exact selected factorization on the raw scale. `center_amplitude` is for rational filter coefficients. `implemented_amplitude` includes synthesis scaling. `direct_shots` uses that last amplitude. `serial_A` includes the optimal constant shift for the serial parity model. `cheb_serial_A` and `cheb_serial_net_lo/hi` price randomized serial Chebyshev orders with a free constant term. `appendix` has its own variable depth, `reflect` respects the cap, `cap` uses \(H=M\) and `wide` uses \(H=2M\). `net` refers to the square of the weighted amplitude at per-run charge \(1+\text{peak query depth}\). The direct column prices the selected split. It need not minimize that weighted quantity.
- `../results/states.csv` encloses ideal variances on the exact algebraic direct split and the unweighted-optimal wide mixture. The spectra `2:1`, `1:1` and `1:1:1` are normalized to trace one. The entropy cutoff applies only to nonzero eigenvalues. Integer trial counts are sufficient for 0.01 statistical error at 95% confidence. They do not include the approximation bias in the 0.01.

The decimal files use directed rounding for certified endpoints and upper charges. The main comparison tables use ordinary display rounding, so two distinct values may look the same.

## Rebuild the high-degree entropy examples

[These six inputs](../entropy/) use a separate design with an exact power structure. Fix the thread count, a known scalar offset, the reciprocal cutoff on nonzero eigenvalues, the Taylor order, the Chebyshev half-degree and the dyadic precision. For instance the first command checks the two-thread response of degree 288 and target polynomial of degree 1,152.

~~~sh
python3 -BO entropy_check.py ../entropy/entropy-2-8.json --params 2 5 8 1024 144 80 --max-bias 1/1000
python3 -BOu entropy_batch.py
python3 -BOu entropy_batch.py example/entropy --write
diff -qr ../entropy example/entropy
~~~

The last two checks may take many minutes. A batch resumes by verifying existing case files, generating only missing ones with `--write`. Use `--only entropy-2-8` to run one case. `entropy_design.py` proposes the Taylor root and rounds a band-limited Horner recurrence. `entropy_check.py` instead bounds the retained coefficients by exact walks on Laurent exponents. It proves the error at the stated cutoff, including the Taylor tail and loss during truncation. Multiplying the resulting one-factor polynomial by itself on every thread is optimal because all maxima coincide at zero. The signs of the powered Chebyshev coefficients give an exact signed optimum without a degree limit via the endpoint certificate.

`unrounded_run_ratio` is the signed-to-direct squared amplitude ratio before rounding up each run count. `unary_weighted_upper` prices one explicit signed expansion. It is an upper bound on the best signed weighted cost. The serial comparison acts on the same observable with its constant term free. Accuracy 0.01 and coverage 95% concern sampling alone. The trace bias is a separate additive bound for nonzero eigenvalues at least `1/cutoff`. A rank bound alone does not imply this promise. The ideal implementation uses an additional index register to control signed walk powers. These larger designs have no gate-list or device claim. The smaller general-purpose benchmarks above include full rational rotation lists.
