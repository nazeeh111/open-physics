# Two-bin certificates with binary multiplicities

[Quantitative bounds, Sections 10–12](../paper/quantitative.pdf) give the mathematical results. The [certificate table](proofs.csv) contains 13 exact minimizing assignments and their enclosures. [The band-pass table](bands.csv) checks the closed formula separately. The two new optimization theorems for fixed numbers of types invoke integer cone algorithms. This software instead uses a search tree of integer boxes. It may need exponentially many steps or more precision for close competitors.

## Reproduce

The commands run in the sibling `software` folder with CPython 3.12 and its standard library. The batch inputs and evidence are already present.

~~~sh
cd ../software
python3 -BOu countcuts_batch.py
python3 -BOu passband_check.py
python3 -BOu -m unittest -v test_countcuts
~~~

The first command verifies all 13 proofs against their external inputs. On the first six cases it also checks the previous optimization certificates from `profiles` or `reserves` and proves that the corresponding enclosures intersect. The second checks each band value against a separate rational series and repeats the trial arithmetic. To generate a second copy in a fresh directory use `python3 -BOu countcuts_batch.py example-counts --build` and `python3 -BOu passband_check.py example-counts --write`.

For a step-limited run, choose a fresh output name and then resume from the verified prefix.

~~~sh
python3 -BO countcuts.py ../countcuts/band-21.types.json example-proof.json --steps 3 --gap 72
python3 -BO countcuts.py ../countcuts/band-21.types.json example-proof.json --resume --steps -1 --gap 72
python3 -BO countcuts_check.py ../countcuts/band-21.types.json example-proof.json --gap 72 --complete --winner
~~~

## Read one certificate

Each row `[a,h,m]` represents $m$ copies of $(x-a)^2+h$. Give the two coordinates as integers or rational strings, with $h\ge0$ the **squared** imaginary part. Multiplicities are positive integers. The rows must have distinct coordinate pairs. This implementation takes at least two rows. For one type every assignment has normalized cost one. Put a reflected pair in the first two positions when possible. The first search variable is the difference of their counts. This often makes many competing assignments fail a single bound.

The smaller bin takes the vector `best` and the other takes the complement in the input multiplicities. Multiply their monic linear factors with representatives $a+\mathrm i\sqrt h$. To implement the normalized input divide one bin by the square root of the maximum of the entire product of quadratics. The structured input gives the factor identity without coefficient expansion.

The [independent reader](../software/countcuts_check.py) checks each split, empty box, point, lower bound and exact symmetry. Taylor tests establish derivative signs. Markov's inequality controls the residual uncertainty. The generator's decimal scores play no role in acceptance. In `proofs.csv` divide each `log2_K2` bound by $2^{\mathrm{denom\_power}}$ to get an endpoint for $\log_2(K_2^2)$. The interval width is at most $2^{-72}$ in these complete proofs. The extra `--winner` check proves that the chosen counts minimize the cost, allowing ties. An unfinished tree supplies no certificate of optimality. Read `frontier` by replay through `verify`. When the gap test cannot decide a comparison, retry from a fresh file with a larger `--precision` and, if needed, a larger `--gap`.

## Examples

The rows starting with `band` encode the positive multiple of the filter $[(27/4)x^2(1-x^2)^2]^m$ determined by monic quadratics, with odd $m$. The raw product has maximum $(4/27)^m$. For $m=2a+1$, the smaller bin takes $(a,a,a+1)$ at $-1,1,0$. There are $3(a+1)^2$ possible first columns. Each proof in this family uses 11 tree instructions. The largest has $m=10^{18}+1$ and 1,247 proof bytes. Count compression is the point of this stress test. No circuit of that depth was simulated or executed.

The `K2_minus_1` bounds in `bands.csv` enclose $K_2^2-1$. At sampling error $0.01$ and confidence $95\%$, `direct_trials` applies $\lceil73780A^2\rceil$ with $A=K_2^2$. The word column gives a lower bound on that same prescription for signed sums of arbitrary squared Chebyshev words with a free constant and at most $0.001$ trace bias in all dimensions. The first row gives no advantage by this comparison. At $m=21$ the direct value is 83,775 and the word lower bound is 92,216. Bias adds to sampling error. These comparisons assume ideal measurements. Unrestricted serial polynomials can change the ranking, and lower sampling amplitude alone does not establish a speedup.
