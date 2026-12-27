# Replaying the unrestricted bounds

## Varying the accepted inputs

The [accepted-input calculation](increments/README.md) gives $\omega_2\le\omega_{\rm c}<0.57488973659604$. It uses the differentiated table from the [shifted squares](expanded/README.md), the [rounding estimate](#rounding-and-growth) below and a second calculation with 642 nonzero coefficients. The [current receipt](../checks/interval-increments.json) contains eleven comparisons. For the proofs and the scope of the checks see the [paper](../paper/increments.pdf) and [Lean notes](../lean/README.md#varying-the-accepted-inputs).

## Rounding and growth

The [rounding paper](../paper/rounding.pdf) gives $\omega_2\le\omega_{\rm c}\le U<0.57488973830424$. For scores near the previous upper bound, the fraction of the accepted mass in **each** endpoint after averaging is at least $4379/20000$ in the exact commuting case. The new calculation uses the differentiated rotation table. The finite rotation table is checked against the earlier result.

Run from the problem directory after the [two expansions](expanded/README.md), with the same log files as below. The comparison with the stored JSON checks all ten thresholds. The last command uses NumPy to test the construction on finite examples.

```sh
python3 -IB checks/commutators.py --logs primary.log finite.log --json \
  --threshold 0.5748 \
  --threshold 0.57485 \
  --threshold 0.5748897383 \
  --threshold 0.574889738304 \
  --threshold 0.57488973830424 \
  --threshold 0.5748897383045 \
  --threshold 0.574889738305 \
  --threshold 0.574889738306 \
  --threshold 0.5748897384 \
  --threshold 0.575 | cmp - checks/interval-commuting.json
python3 -IB checks/test_commutators.py
python3 -IB checks/rounding.py
```

Omit `--logs primary.log finite.log` to use the printed tables. The three input digests and the size and cost estimates are still checked. The faster `--tables-only` option skips the input scan and changes the `input_sizes_checked` field. Neither option redoes the integer elimination.

## Signed estimate below the trial score

[Section 6](../paper/bellwords.pdf#page=11) gives $\omega_2\le\omega_{\rm c}<0.574889738306$. It uses the same two tables as the shifted squares, with a new estimate for the signed term. The second calculation using only finite rotations gives $\omega_{\rm c}<0.57488973831$. These comparisons allow equality at the individual rational endpoints.

Run from the parent problem directory after the [two expansions](expanded/README.md). The transcripts are needed to check the data against the expansions. Without them the first command checks the calculation from the printed totals. The last test checks the order and sign of both insertions on the cubic strategy.

```sh
python3 -IB checks/signed_trial.py --logs primary.log finite.log --json \
  --threshold 0.5748 \
  --threshold 0.57485 \
  --threshold 0.5748897383 \
  --threshold 0.574889738306 \
  --threshold 0.57488973831 \
  --threshold 0.57488973839999999999 \
  --threshold 0.5748897384 \
  --threshold 0.575 > signed.json
cmp checks/interval-signed.json signed.json
python3 -IB checks/test_signed_trial.py
python3 -IB checks/trial_moments.py
```

## Shifted Gram squares

The [paper](../paper/projection.pdf) proves $\omega_2<0.5748897384$ for the unrestricted supremum. The [reproduction guide](expanded/README.md) gives two expansions, the two rotation calculations, the tests of the input data and the comparison of their output tables. Both expansions use 640,017 coefficient labels. The endpoint is strict because the residual at the trial parameter is negative and the estimated slope is below one.

## Signed correction

The [earlier paper](../paper/correction.pdf) proves
$$
\omega_2\le\frac{23455574688169176559657078543720157483}{40799997503040000000000000000000000000}<0.574891572.
$$
The [reproduction guide](extended/README.md) gives commands for the main calculation and the second expansion with finite rotations. Both start from the [larger factors](extended/factors.json.gz). Neither uses the numerical bounds below. The [first calculation](extended/bound.py) verifies all 512,564 signed coefficients, the 445 selected terms after rotation elimination, the diagonal payment and the new Gram square. The [physical expansion](extended/direct.py) agrees before elimination. With [finite rotations](extended/finite.py) all residual coefficients enter the final calculation.

## Residual bounds

The [refinement](../paper/charges.pdf) yields the unrestricted upper bound
$$
U'=\frac{24433219335668852547707044310901901}{42499999609000000000000000000000000}<0.57489928378.
$$
The five classes of residual terms use the common-direction Bell overlaps. The calculation also uses a lower bound $23\cdot10^{18}$ on the input variation for scores above the threshold in the paper. Six signed diagonals extract a positive combination of the branch masses from the ordinary squares. The signed coefficient list is identical to that in the underlying proof. The width of this earlier interval lies strictly between $0.00008412756976888514$ and $0.00008412756976888515$.

First check the residual sums and the input estimate from this directory. These commands give the [first version](https://github.com/nazeeh111/open-physics/blob/b62918851064409f2c54fc28200cfac92c61fa8d/problems/two-copy-cloning/paper/charges.pdf) of the refinement. The short command checks the projected input rows and both rational comparisons with the five absolute sums in each column as inputs. The full command also expands the factors and reproduces the main sums. The last two start from the [compressed coefficient list](ledger.txt.gz), whose decompressed digest is checked against both earlier expansions. They verify the main and finite-rotation columns separately. The last one also needs Clang++ with C++17 support.

```sh
python3 -IB ../checks/reprice.py
python3 -IB ../checks/reprice.py --full
python3 -IB ../checks/reprice.py --ledger
python3 -IB ../checks/reprice.py --rotations
```

| Question indices | Main | Finite rotations |
| --- | ---: | ---: |
| 0,0 | 730698049737579207856 | 730965347262971815088 |
| 0,3 | 184823248664556828620 | 185124212472092338380 |
| 1,1 | 1052708338339804421600 | 1053300717870342057312 |
| 1,2 | 218732676792789242524 | 219415992915744481884 |
| 0,1 | 739827786642857440944 | 742260845192736010160 |

Question indices count from zero in binary order. Diagonal empty words are excluded. Before diagonal subtraction, the second comparison gives $2931988301560651267796659238956703/5099999953080000000000000000000000$. The [numerical pins](reference.json) refer to the underlying variational estimate below. The residual verifier checks the two intermediate fractions.

Run the following for the six [diagonal matrices](../checks/diagonal.json.gz). The [driver](../checks/diagonal.py) checks the norm identity both by axis autocorrelation and, with `--direct`, by expanding all terms. It uses the residual sums above as inputs. The [integer pivot test](../checks/diagonal.cpp) needs C++17 with signed 128-bit integers. The default uses forward elimination and `--reverse` also runs the opposite order.

```sh
python3 -IB ../checks/diagonal.py --direct --reverse
```

The 4,760 pivots are positive in each order. In the notation of the paper the amounts subtracted from the two prices are $28307912605991398660608$ and $33235533033344051447808$. The second column then gives $2931986320361770910688328362573983/5099999953080000000000000000000000$.

## Variational certificate

From this directory run `python3 -IB variational.py` with Python 3.10 or later. The main verification needs only the standard library. It reads [the integer factors](variational.json.gz) and checks the file digest, word operations, generator symmetries, exact divisibility, projection character sums, rotation equations and the bound on the input increments. The earlier [word routines](verify.py) are used in this calculation. There is no dependence on the earlier numerical upper bound. The word routines bound their caches to limit peak memory. Eviction only recomputes the same integer operations.

| Quantity | Exact value |
| --- | ---: |
| Integer scale $D$ | 100000000000000 |
| Input cost $T$ | 486333484233480411054080000 |
| Endpoint coefficient | 45991962854065677338009322608 |
| Mixed coefficient | 45991980198540876169100125104 |
| Absolute residual | 2926790100177587141544 |
| Upper bound | 91983948513304816060781332261 / 160000000000000000000000000000 |

For each block, factor column and target branch, group input rows by their source branch. Add the absolute coefficients inside each group, square each sum and add all the squares to obtain $T$. Since the four source vectors have total squared norm one, Cauchy–Schwarz gives the required bound on the sum of squared input increments. See [the proof](../paper/variational.pdf) and [the Lean inequality](../lean/Cloning/Grouped.lean).

For a maximizing sequence, average over the player and bit symmetries. Write $a_0$ and $a_1$ for the limiting squared norms of one endpoint and one mixed branch. Section 4 of the [paper](../paper/variational.pdf) proves

$$
a_0+a_1=1/2,\qquad 7/32\le a_0\le a_1\le9/32.
$$

With $d_0,d_1$ the two diagonal coefficients and $R$ the sum of absolute values of the remaining coefficients, the program checks $d_0\le d_1$. The upper estimate is

$$
U=\frac{7d_0+9(d_1+R)}{128D^2}.
$$

The earlier bound using only the normalization and the same coefficients would be $0.5748997890666372043335908331$. The sharper weights use a three-question inequality applied twice to the four accepted vectors. [BranchMass.lean](../lean/Cloning/BranchMass.lean) proves the finite comparison at a high eigenvalue and [Variational.lean](../lean/Cloning/Variational.lean) proves the arithmetic implication under the stated hypotheses.

Both independent upper estimates are strictly below $5749/10000$. The proof uses $B=23013/10000$ to evaluate the quadratic variation. The checker verifies $4T\le D^2$ and the strict bound $4U<B$ for the rational number $U$ in the last row. To see why this suffices, put $\Lambda=4\omega_2$. For a maximizing sequence, the sum of variations at $B$ is at least $(B-\Lambda)A$ where $0\le A\le T$. The exact expansion bounds $D^2\Lambda+4(B-\Lambda)A$ above by $4D^2U$. If $\Lambda\ge B$, the same expression is at least $BD^2$, a contradiction. Thus $\Lambda<B$ and the variations at $B$ have nonnegative sum. The expansion gives $\omega_2\le U$.

The data contain 6 ordinary square blocks, 38 projected square blocks, 3 one-sided gate blocks and 3 joint blocks. There are 238,130 nonzero signed coefficients before elimination. Rotation equations use a list of 345,296 labels. The checker uses 138,481 pivots and charges the absolute value of every residual coefficient. All these operations use integers or fractions.

### Independent expansion

Run `python3 -IB ../checks/variational_direct.py` with Clang++ and C++17 support. The [independent implementation](../checks/variational_direct.py) expands individual physical vectors and computes the joint variation by polarization. [Its C++ component](../checks/physical.cpp) multiplies binary Pauli phases and uses signed 128-bit arithmetic with overflow traps. The program needs temporary space under the checks directory. It generates the finite rotation rows in [rotations.cpp](../checks/rotations.cpp) and compares 512 evenly spaced labels with the separate Python implementation. Use `--python-rotations` to generate all these rows in Python. Both modes use the same exact rational elimination.

Before the pivot substitutions, the two implementations compute the same SHA-256 digest of all 345,296 signed decimal coefficients, one per line in the file's label order, with LF line endings. The second implementation uses a separate set of finite rotations through π/4, giving 154,496 pivots and residual 2931067115713886702824. Its bound is

```text
91983948518116458539118338701 / 160000000000000000000000000000
```

The difference comes from the coordinates used to bound the residual. Applying the main elimination to the second integer expansion reproduces the table exactly. The [reference values](reference.json) pin both bounds and the digests. The [replay record](replay.txt) gives the commands, source digests and final lines of the checks.

```text
a3732160d3f8fa6017499caba5b90ab5c046cc9108e8339e4396de67d8b83343  variational.json.gz
1167e3d40194d99f5d402150f0912b209c678d85ae2c61a5911eb2c09923e2f0  signed coefficients
```

## Replay the interval receipt

Run from the parent problem directory. The [earlier trial record](../checks/interval-projected.json) uses the shifted squares. The calculation verifies the cubic strategy and the strict bound from the integer factors. It can take hours. To skip only the expansion add `--from-ledger`. This changes the status field.

```sh
python3 -IB checks/test_projected_interval.py
python3 -IBu checks/interval.py --projected --json \
  --threshold 1437/2500 \
  --threshold 11497/20000 \
  --threshold 0.57488973839999999999 \
  --threshold 0.5748897384 \
  --threshold 0.57488973840000000001 \
  --threshold 57489157/100000000 \
  --threshold 23455574688169176559657078543720157483/40799997503040000000000000000000000000 \
  --threshold 28744578583/50000000000 \
  --threshold 143722893/250000000 \
  --threshold 24433219335668852547707044310901901/42499999609000000000000000000000000 \
  --threshold 5749/10000 \
  --threshold 23/40 \
  --threshold 574815156205630467889643452329762920101257/1000000000000000000000000000000000000000000 \
  --threshold 287407578102815233944821726164881460050631/500000000000000000000000000000000000000000 > projected.json
diff -u checks/interval-projected.json projected.json
```

For the [previous interval](../checks/interval-extended.json), the following calculation starts with the integer factors and verifies the strategy and the signed correction. It uses the forward order of the six matrix tests. Thresholds are compared with exact rational arithmetic. The last two straddle the cubic strategy’s score. The upper threshold of that pair is still inside the unresolved interval.

```sh
python3 -IB checks/test_extended_interval.py
python3 -IBu checks/interval.py --extended --json \
  --threshold 0.5748 \
  --threshold 0.57485 \
  --threshold 0.57489157 \
  --threshold 23455574688169176559657078543720157483/40799997503040000000000000000000000000 \
  --threshold 0.57489157166 \
  --threshold 0.574891572 \
  --threshold 24433219335668852547707044310901901/42499999609000000000000000000000000 \
  --threshold 0.5749 \
  --threshold 23/40 \
  --threshold 574815156205630467889643452329762920101257/1000000000000000000000000000000000000000000 \
  --threshold 287407578102815233944821726164881460050631/500000000000000000000000000000000000000000 \
  > extended.json
diff -u checks/interval-extended.json extended.json
```

The [long calculation](extended/README.md) requires a C++17 compiler with signed 128-bit integers. To omit only the expansion, add `--from-ledger`. This checks the stored coefficients by digest and changes the status field in the output. A run with `--inputs-only` gives no upper bound. The [tests](../checks/test_extended_interval.py) check the input digests, the published fractions and comparisons, and rejection of incompatible options.

The ten comparisons for the previous bound check the explicit strategy, the signed coefficients by digest, the full residual elimination, the input estimate and the six forward pivot runs. For a fresh expansion of all factors as well, omit `--from-ledger`. That changes the status field in the record.

```sh
python3 -IB checks/test_diagonal.py
python3 -IB checks/interval.py --diagonal --from-ledger --json \
  --threshold 0.5748 --threshold 23/40 --threshold 0.57485 \
  --threshold 24433219335668852547707044310901901/42499999609000000000000000000000000 \
  --threshold 0.5748993 \
  --threshold 24433235845659522190276468280757901/42499999609000000000000000000000000 \
  --threshold 0.57489967820815510037988332663125 --threshold 0.5749 \
  --threshold 0.574815156205630467889643452329762920101257 \
  --threshold 0.574815156205630467889643452329762920101262 \
  > diagonal.json
diff -u checks/interval-diagonal.json diagonal.json
```

The earlier record uses a fresh expansion and stops before diagonal subtraction. All three modes exit 2 on a failed check or malformed request. A successfully checked interval can still leave a target unresolved. The test suites cover arithmetic, output and failure paths and omit the expensive expansions.

```sh
python3 -IB checks/test_interval.py
python3 -IB checks/interval.py --json \
  --threshold 0.5748 --threshold 23/40 --threshold 0.57485 \
  --threshold 24433235845659522190276468280757901/42499999609000000000000000000000000 \
  --threshold 0.57489967820815510037988332663125 --threshold 0.5749 \
  --threshold 0.574815156205630467889643452329762920101257 \
  --threshold 0.574815156205630467889643452329762920101262 \
  > replay.json
diff -u checks/interval-example.json replay.json
```

The earlier command checks eight thresholds in one expansion and then groups the errors in that expansion by question pair. The full checks require several gigabytes of memory. Run without `-O` because the lower-bound checks use assertions.

For a rational threshold $x$ with $9\le16x\le10$, substitution into $p(t)=t^3-14t^2+47t-26$ is exact. The derivative is positive at 9 and increasing thereafter. Thus $p(16x)<0$ certifies $x<\tau/16$. The upper comparisons use the rational certificate directly. Subtracting the **upper** end of the open cubic enclosure gives the lower endpoint for the gap. The decimal display rounds the two ends outwards.

The primary check compares the input cost before expanding the Gram factors. The secondary finite-rotation value in [reference.json](reference.json) is checked separately by [variational_direct.py](../checks/variational_direct.py). Run that script as described above for a second expansion. The receipt checks numerical evidence under the paper’s argument. The Lean coverage is described [separately](../lean/README.md).

## Earlier certificate for every accepted tuple

Run the following here with Python 3.10 or later. The main verifier needs only the standard library.

```sh
python3 -IB verify.py accepted.json.gz
```

The checker adds the objective and nonnegative squares, identifies signed moments and performs rational elimination using rotation identities. It accepts a rectangular factor for each square block, so there is no numerical test of positive semidefiniteness. Its final floating-point line is a display of an already computed fraction.

| Quantity | Exact value |
| --- | ---: |
| Scale | 100000000000000 |
| Endpoint coefficient | 46024515712934785225154888576 |
| Split coefficient | 46024515665220009248408885440 |
| Absolute residual away from these two coefficients | 53646195035204206613216 |
| Bound | 1438267792472806888417546931 / 2500000000000000000000000000 |

The certificate contains 6,335 labels and five rectangular factors. The order of the labels chooses pivots. The checker constructs the identities itself, uses 1,355 pivots, and accounts for every remaining coefficient. The proof of the correspondence between this calculation and the game is in [Sections 2–5](../paper/accepted.pdf).

### Independent computation

From this directory, `python3 -IB ../checks/direct.py` uses Clang++ with signed 128-bit integers and overflow trapping. This optional check pins the input SHA-256, expands the physical rows without the relative-permutation shortcut, and computes Pauli phases using the binary exponents of X and Z. It verifies a digest over the entire unreduced integer coefficient list.

It then averages over rotations through π/4 in all three coordinate planes. This alternative elimination gives 1,435 pivots and the independent upper bound

```text
1438267801449409770401366627 / 2500000000000000000000000000
```

Finally it feeds the direct integer expansion to the primary elimination routine and checks both coefficients, the residual and the bound in the table. The two rotation calculations use different pivot lists. A residual estimated by the sum of absolute values need not be invariant under a change of coordinates.

### File digests

```text
f10585e6fd548ffb374625bf80c8138c419dae985ebf8f4c39f291751b84682d  accepted.json.gz
2cabe8a1628188facdfe7aec28ecae3fbee3eee8eb2f7bdc7b88dafb6821144a  verify.py
309afc34d38ead1e01bf959d32676a5565a3ab3e2cee68cdee1ce1a3c5fe192b  direct coefficient stream, one signed decimal per line with LF endings
```
