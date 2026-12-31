# Endpoint profiles for balanced polynomial factors

The [paper](profiles.pdf) studies the coefficient of $\sqrt n$ in the worst balanced two-factor cost with a fixed number of complex root locations. It includes a calculator for the weighted problem that defines the coefficient.

## Results and scope

A site is one distinct location in a list. If it occurs on both sides it counts once per side. The positions, counts and separation of the sites are unrestricted.

- With at most $r+1$ sites in the original polynomial, the limiting coefficient is at most $\exp(O(\log^2(2r)))$. This estimate concerns the limit for each support size.
- The paper bounds the list lengths and the largest modulus on every positive superlevel set. With only a bounded number of odd multiplicities the cutoffs are polynomial in $r$. The decay powers for fixed support are sharp. Corollary 5.1 bounds the effect of unequal list lengths and large entries.
- A pair of lists of odd total length $T$ can be realized at even degree $n\ge100 T^2\log(2n)$ with one-sided logarithmic loss at most $5T^2\log(2n)/n$. There is an explicit additional condition for a two-sided estimate.
- An exact three-site calculation shows that this error scale is sharp for the construction. For $T=4h+1$ the realized cost is exactly one at $n=4h(h+1)$ for all sufficiently large $h$.

Whether the limiting coefficients stay bounded independently of support remains open. The results apply to one exact factorization model. They give no general quantum query or measurement lower bound.

## Calculate a coefficient

Use Python 3.12 with the standard library. From the study directory run

~~~sh
python3 -BSO software/profile.py software/example.json
~~~

In the [source archive](arxiv/profiles.tar.gz) run the software commands from its ancillary directory `anc`. The input file is a JSON object with two lists, `A` and `B`. Each row gives the real part, imaginary part and positive integer multiplicity of one site. Use integers or rational strings for coordinates. The combined length must be odd.

~~~json
{
  "A": [["1/4", "1/3", 3], ["7/5", "1/40", 2]],
  "B": [["-2/7", 0, 1], ["3/2", "-1/9", 3]]
}
~~~

The entry `log_C_squared_times_10^12` gives integer lower and upper endpoints for $10^{12}\log C^2$, using natural logs. Divide by $2\cdot10^{12}$ and exponentiate to obtain bounds for $C$. The selected counts are listed in input order. The upper endpoint applies to the supplied witness. The lower endpoint applies to every feasible choice. A narrow enclosure alone does not prove uniqueness.

For the example the output selects one occurrence from each site. The independently checked optimum satisfies

$$
0.5949194958700764286647 \le C^2 \le 0.5949194958700764286648 .
$$

The search is exhaustive by counts and can take exponential time. The output is certified by exact arithmetic in a successful run. The program reports a failure if the requested interval cannot be enclosed within the fixed log precision or subdivision depth. It does not return an uncertified approximation in that case.

## Repeat the checks

~~~sh
python3 -BSO software/profile.py --check
python3 -BSO software/sturmcheck.py
python3 -BSO software/examples.py
python3 -BSO software/comparisons.py
python3 -BSO software/paths.py
python3 -BSO software/plot.py
python3 -BSO software/transition.py
~~~

- The calculator uses Bernstein coefficients for the derivative signs, directed integer logarithms and complete interval subdivision. Its own checks include an independent real-root computation.
- The Sturm verifier expands the repeated factors directly. It uses an independent critical-point calculation and rational Taylor estimates for exponentials. It checks all 19 count vectors for the complex example, 43 further inputs and eight deliberately incorrect outputs.
- The finite examples use rational root coordinates and centers rounded down to the $2^{-76}$ grid. The comparison script verifies the displayed constants and the error comparisons for the 18 examples at degrees $2^{17}$ and $2^{25}$.
- The path checks implement two special families with exact integers. They verify the changes in counts and the signed comparison. They make no optimality claim for these families.
- The plot program checks 644 displayed coordinates for the complex example. The figure is an illustration. The calculator bounds the continuous maxima independently of the plotting grid.
- The transition program checks the two limiting curves and all allocations for 19 finite inputs, including the three exact costs of one.

All mathematical proofs are given in the paper. Numerical checks do not replace any theorem.

## Rebuild the PDF

From the study directory with pdfLaTeX, AMS classes, Latin Modern, TikZ, microtype, booktabs and mathtools installed, run

~~~sh
python3 -BSO build.py
python3 -BSO build.py --match
~~~

The first command checks each archive member and compiles the archive in a clean temporary directory. The second also requires the resulting PDF to match the supplied bytes, which depends on the installed TeX distribution and fonts. Use `python3 -BSO build.py --write` to rebuild both release files after modifying a listed source. The archive compiles from `profiles.tex` without running the Python programs.
