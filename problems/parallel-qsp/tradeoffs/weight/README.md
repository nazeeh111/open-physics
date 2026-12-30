# Balanced polynomial factors with a common weight

[Read the paper](weight.pdf) or [download the source archive](arxiv/weight.tar.gz).

Two factors of a polynomial can reach their largest values at different points. The product of their individual weighted norms can therefore exceed the weighted norm of the product. We choose the roots in the two factors but give each factor exactly half of the log weight.

For a nonzero complex polynomial $P$ on $I=[-1,1]$ we minimize

$$
  \mathcal K_g(P) =
  \min_{FG=P,\ |\deg F-\deg G|\le1}
    \frac{\|e^{g/2}F\|_I \|e^{g/2}G\|_I}{\|e^gP\|_I}.
$$

The denominator is positive, and all norms are uniform on the full interval.

## Start with the results

* **Degree and smoothness.** With degree $m\ge1$ and an $L$-Lipschitz log weight, the best split costs at most $C(m+L)\log^C(10m)$. The logarithmic loss is independent of $L$. Sections 4 and 5 use a comparison function for each test point, and measure endpoint distances relative to a segment whose length can shrink with $L$.
* **One split for a whole class of weights.** For any continuous, nondecreasing and subadditive modulus $\Omega$ with $\Omega(0)=0$, put $E(x)=\max_y|P(y)|e^{-\Omega(|x-y|)}$. One worst admissible log weight for every split simultaneously is $g=-\log E$. This is the robust optimization in Section 2.
* **Three growth rates at a fixed polynomial.** For $\Omega(t)=Bt^\alpha$, $0<\alpha\le1$, let $o$ count distinct roots on $I$ having odd multiplicity and let $t$ count roots outside $I$ with multiplicity. As $B$ increases the worst cost grows as $B^{\nu/\alpha}$ with $\nu=0$ if $o=0$, $\nu=1/2$ if $1\le o\le t+1$, and $\nu=1$ otherwise. The leading constants depend on the fixed polynomial and exponent.
* **Exact degree two.** Section 3 maximizes over the quadratic too. For $\Omega(t)=\log(1+9t/16)$ the exact cost is eight at roots $-7/9,7/9$. Fixed endpoint roots and roots that move with the modulus can have different leading constants.
* **The sharp penalty for nearby pairs.** Let $Q=\prod_{i=1}^M(x-a_i)(x-b_i)$ where $a_i$ has positive distance $r_i$ from $I$ and $|a_i-b_i|\le\eta r_i$ with $0<\eta\le10^{-6}$. Section 7 proves $\log\mathcal K_g(PQ)\le\log\mathcal K_{g+\log|Q|}(P)+C\eta\log(2M)$. This order of loss is necessary for some common weights, even when every root of $Q$ can be reassigned freely.
* **When freeing a block helps.** Corollary 7.4 treats the same polynomial $B^2 Q$ under two allocation rules. For all $M,N\ge1$ there are examples with a prescribed positive polynomial $B$ of degree at most $N$ on each side. The best log cost then is at least a constant times $\eta\min(\log(2M),\log(2N))$. With free assignment of all roots, the cost is exactly one. Taking $N=M$ gives the sharp order above. The high-degree examples use polynomial interpolation at a finite set of tests. Their constants are large.

## See both costs on one example

Run the exact calculation for Figure 5 with $M=2$ and $\eta=10^{-6}$.

~~~sh
python3 -BSO software/reassign.py --pairs 2 --eta 1/1000000
~~~

The program defines the three linear factors $U,V,B$ and enumerates every balanced allocation for $B^2U^3V$. Requiring one $B$ per factor gives a cost between $1.000000308653893$ and $1.000000308653894$. Moving both copies of $B$ to one side allows $B^2U$ and $U^2V$. Their maxima coincide, so the free cost is exactly one. The numerical difference is small at this separation. The example demonstrates a distinction between the two optimization problems. The script accepts other positive integers $M$ and rational $0<\eta\le10^{-6}$ for the same linear-block family. It uses rational curvature bounds and compares endpoint values throughout.

## Certified small-instance factorization

Use CPython 3.12 and the standard library. Work from this directory or from `anc/` in the unpacked archive. The factorizer takes a list of rational real roots, with repetitions, and a nonnegative rational $\gamma$. It chooses a balanced split to minimize the worst cost over all log weights of modulus $\log(1+\gamma t)$.

~~~sh
python3 -BSO software/common.py --roots=-1,0,0,1 --gamma 12 --cells 256 --save trial.json
python3 -BSO software/verify.py --roots=-1,0,0,1 --gamma 12 trial.json
~~~

Use a new file for `--save`. The factors are monic products of the displayed root lists. The example returns $(x-1)(x+1)$ and $x^2$ with robust cost in $[22.1902100,22.2488561]$. Their assignment is certified uniquely optimal up to order, scalar normalization and identical copies. Every possible degree-balanced split is checked. A larger `--cells` value may separate the contenders when the first enclosures overlap. It increases the work. Enumeration has exponential worst-case cost and the envelope calculation is quadratic in the mesh size.

The reader checks polynomial identities, the entire interval by Bernstein controls, the lower norm witnesses by interpolation with an exact second derivative bound, and the optimization over all multiplicity splits. Cost endpoints are nonnegative decimal strings with seven fractional digits. The approximation factor uses the same format or the exact string `1`. Its change of basis and enumeration are independent of the generator. It tests each file against the instance named inside. Specifying `--roots` and `--gamma` also binds it to your input. A verified file with `unique: false` gives a certified enclosure and approximation factor. It may leave optimality undecided.

## Reproduce the paper

~~~sh
python3 -BSO software/verify.py cases/*.json
python3 -BSO software/examples.py
python3 -BSO software/test_common.py
python3 -BSO software/weighted.py
python3 -BSO software/pairs.py
python3 -BSO software/reassign.py --test
python3 -BSO software/contact.py
~~~

* [All five checks](cases/) have unique optimal assignments in the sense above. The doubled example has exact cost one. The interval $[7.9996910,8.0000000]$ from the generic method for the quadratic is consistent with its exact analytic value eight.
* [The example generator](software/examples.py) accepts `--save DIRECTORY` to generate the JSON files in a new directory. [Independent checks](software/test_common.py) cover 24 additional inputs and 34 deliberately altered files and two inexact or boolean instance checks.
* [Weighted tests](software/weighted.py) check 13 rational extremizers, 24,718 scalar cases, 3,024 Vandermonde comparisons, 5,151 modified-distance slopes and 2,250 shell sums. The decimal table at the end illustrates the asymptotic, without serving as a certificate.
* [Pair tests](software/pairs.py) check the disk estimates on finite examples, the number of required moment constraints, and the constants in the fixed-scale binary tree. For $\eta=10^{-6}$ the program certifies the signed log oscillation from below for all 8,788 balanced assignments up to exchange on the lists for $1\le M\le8$. It uses rational arithmetic and integer cross products. It also checks 354 exact kernel values, 35,235 degree budgets and 16,935 comparisons between the endpoint and a leaf at every feasible tree depth of at least two for those lists. The test heights for the two aligned factors are rounded by exact integer comparisons. These checks avoid expanding the very high degree common polynomial.
* [The reassignment program](software/reassign.py) checks 96 rational instances when run with `--test`. It lists the multiplicities of all three root types and rounds cost intervals outward by integer square roots.
* [The polynomial construction](software/contact.py) builds the complete degree-224 rational polynomials $A_1,A_2$ for roots $2,2+10^{-6}$ and $B=A_1A_2$. Each degree-449 free factor peaks at $-1$. The verifier uses positivity of transformed coefficients on both halves and 900 sign checks for the two maxima. The prescribed log cost exceeds $0.33\cdot10^{-6}$.

## Scope and sources

A shared polynomial block $B$ in two slots gives the special weight $g=2\log|B|$. If the block can be reassigned, the optimized unweighted cost may be smaller. The mathematical worst weights need not be polynomial moduli. The power results do not give measurement lower bounds or optimal sample costs. The fixed-degree example solver does not implement the full asymptotic existence proof. There is no Lean formalization of the present results in this package.

The [earlier unweighted bound](https://github.com/nazeeh111/open-physics/blob/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/paper/quantitative.tex) supplies the signed-unit selection lemma and the unweighted method. The [separation theorem](https://github.com/nazeeh111/open-physics/blob/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/paper/endpoints.tex#L1061-L1080) is used for a polynomial with distant zeros. The [sparse mesh theorem](https://github.com/nazeeh111/open-physics/blob/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/paper/mesh.tex#L117-L142) already handles a single eligible angle per interval in the freely assigned problem, including a fixed number of slots. [Its approximation corollary](https://github.com/nazeeh111/open-physics/blob/5cd2c86106f1499ccd18ccb0d6453fef9986802a/problems/parallel-qsp/paper/mesh.tex#L299-L316) also concerns free assignments.

## Typesetting

Run pdfLaTeX three times on `weight.tex` in this directory or in the unpacked source archive. In a checkout, `python3 -BSO build.py --match` rebuilds from the archive and compares the PDF. It requires the same TeX distribution and fonts for byte identity.
