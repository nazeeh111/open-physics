# Certifying splits of a filter with roots near both ends

The input specifies the amplitude
$$
 P(x)=\prod_j(1+v_jx/d)^{m_j}
$$
for one variable $x$. The normalized response is $R=P^2$ with maximum one at zero. A row chooses how many copies of each type go to the first factor. All other copies go to the second. The proof compares the two continuous sup norms on $[-1,1]$.

## A first computation

Use CPython 3.12 and the standard library. Start in the sibling [software](../software/) directory.

~~~sh
out=$(mktemp -d)
inp=../edges/one-256.input.json
python3 -BO edge_split.py "$inp" "$out/row.json" --exact
python3 -BO edge_check.py "$inp" "$out/row.json" --exact
~~~

This example has 512 roots at three locations. The optimal absolute slope is $1/32$. Its two factors need 18,887,969 trials under the sufficient rule below. Each has degree 256.

The JSON input contains a positive integer `den` and a list `slopes`. Each distinct signed numerator appears in one pair `[numerator,multiplicity]`. The actual root is $-d/v_j$. A positive integer multiplicity counts amplitude roots. The magnitudes obey $1\le |v_j|/d\le17/16$. There must be an equal, positive, even number $q$ of each sign counting repetitions and a total signed sum of zero. For example, `{"den":64,"slopes":[[64,3],[68,1],[-65,4]]}` gives $q=4$. No root finder is needed.

## Read the result

* `slope` is the exact minimum absolute derivative of either factor at zero when both factors have value one there.
* `exact_choice` reports whether the indicated row has been proved to minimize the product of the two norms. Use `--exact` to require this proof. Omitting it permits a certified approximation. Even a unique slope minimizer can lose on the true cost.
* `log_min` encloses the natural logarithm of the **best** cost. `log_norms` encloses the logarithms for the **assigned** factors. `K_lo` and `K_hi` enclose the minimum with the same upper bound also valid for the assigned row. `K_row_lo` is a lower bound on the assigned row. The decimal endpoints are rounded outward. Use the fractions to resolve extremely small excesses. All trial ceilings use the unrounded rational log enclosures. For example, the displayed decimals for the outlier at $q=2^{80}$ do not resolve the ceiling. The reader gives 89,194,546,971,167,340,509,821,665,569 at both ends.
* `trials_lo` and `trials_hi` enclose the optimal integer prescription $\lceil73780q K^4\rceil$. This uses independent ideal bounded observations, sampling error $1/(100\sqrt q)$ and confidence at least 95%. The upper count works for the supplied row. Each direct trial consumes two copies of the input, including on failure.
* For $q\ge256$, `serial_hi` gives a sufficient prescription for an approximation by two definite-parity serial terms at degree cap $q$, one copy per trial. It adds trace bias at most $7(91/100)^q$. For a Gaussian target $\exp(-2q\mu x^2)$ with $\mu=\sum m_j(v_j/d)^2/(2q)$, add `gaussian_bias_hi` to either bound. That estimate can be loose at small $q$. The serial terms are justified by a Chebyshev truncation argument. The programs do not compile either schedule into gates. There are no hardware measurements.

## When to switch solvers

The constructor first pairs adjacent magnitudes. If necessary it uses an integer subset-sum search. It keeps bit sets for the positive terms taken and negative terms omitted at each cardinality. The reader imports no optimizer. It checks zero directly, uses an integer residue or a three-type proof when possible, and otherwise reconstructs reachable sums with a dictionary and capped multiplicities. The continuous estimate uses a Taylor value and a derivative residual with a strict curvature bound. All checks remain active under `python3 -BO`.

A previously completed output is rechecked against the separate input. Use a fresh output path for a new search mode. `--enumerate` bypasses the nonzero shortcuts only when creating a new certificate. A resumed run verifies the rule in the file. The bit-set estimate is limited to 100,000,000 bits, excluding interpreter overhead, and the separate dictionary to 240,000 states per step. The search can stop at those limits. For general exact search try [the integer solver](../tradeoffs/prices/) or the [three-site solver](../tradeoffs/triangles/).

In [the perturbed example](perturbed.input.json) the slope-minimizing choice has certified cost above 1.000010709652. The [general optimum](general/perturbed.json) is below 1.000010703668. Both give the same rounded trial prescription. This is an intentional negative test of the slope criterion. Replay it independently with

~~~sh
python3 -BO edge_eight.py ../edges
python3 -BO edge_check.py ../edges/perturbed.input.json ../edges/perturbed.proof.json
PYTHONPATH=../tradeoffs/prices/software python3 -BO edge_compare.py ../edges general
~~~

The first calculation checks 35 complementary pairs of splits of each of two individual polynomials. It brackets the three stationary points of every quartic by rational bisection between its four real roots. It uses no logarithm implementation.

## Replay and regenerate

The [main table](bounds.csv) has 35 inputs. The short proofs settle 27 true minimizers and all 35 integer prescriptions. Six [integer comparisons](general/bounds.csv) and eight [three-site comparisons](triangle/bounds.csv) check the global intervals separately. Two inputs are common to the two comparisons. Both comparison tables count the stored certificate bytes. Their formats differ and their sizes do not measure execution speed.

~~~sh
python3 -BO edge_suite.py ../edges
PYTHONPATH=../tradeoffs/triangles/software python3 -BO edge_compare.py ../edges triangle
PYTHONPATH=../tradeoffs/prices/software python3 -BO edge_compare.py ../edges general
python3 -BO edge_eight.py ../edges
python3 -BO -m unittest -v test_edge
python3 -BO figures_angles.py > "$out/figures.tex"
~~~

Use the `out` directory created above. To regenerate from definitions, give a new directory. Repeat any interrupted batch. Completed rows are verified before reuse. If an older solver reports a pending search, repeat the same command to continue from its checkpoint.

~~~sh
python3 -BO edge_suite.py "$out/fresh" --build
PYTHONPATH=../tradeoffs/triangles/software python3 -BO edge_compare.py "$out/fresh" triangle --build
PYTHONPATH=../tradeoffs/prices/software python3 -BO edge_compare.py "$out/fresh" general --build
python3 -BO edge_eight.py "$out/fresh"
~~~

The accompanying analytic proof classifies scales in a limit. These finite programs address the filter family above. They do not search for the constants in the asymptotic theorem.
