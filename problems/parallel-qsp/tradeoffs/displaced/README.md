# A local count condition for balanced factors with displaced complex zeros

[Read the paper](displaced.pdf) · [Download the LaTeX source, examples and checks](arxiv/displaced.tar.gz)

A degree-$n$ polynomial is split into two factors of degrees differing by at most one. Multiply their uniform norms on $[-1,1]$ and divide by the norm of the whole polynomial. The least possible ratio is $K_2$. Each root occurrence is assigned to one factor. Multiplicities count.

**Theorem 1.1 gives $K_2\le n^{1/2+o(1)}$ under a local count condition and geometric assumptions.** The exponent $1/2$ is sharp. The unrestricted complex-root case remains open.

## The two lists

Write a root as $t+ib$ after reflecting to $b\ge0$. This reflection leaves all the norms unchanged. Divide the list into primary and displaced entries. The main case has arbitrary real roots in the primary list. The displaced entries can have many different heights above a single real coordinate, even when a primary root is also present there.

For each list $\mathcal C$, the weighted count at a real position $x$ and scale $r$ is

$$
 m_{\mathcal C,x}(r)=\sum_{w\in\mathcal C}
                \frac{r^2}{r^2+|x-w|^2}.
$$

Close roots count about one, and far roots count according to an inverse square. The theorem requires the displaced count to be at most a sufficiently small fixed fraction of the primary count, for every $x\in[-1,1]$ and $0<r\le1$. For real primary roots the fraction $1/6400$ suffices.

Nonreal primary roots are also allowed. In that case use $b_a\le\kappa|t_a-t_w|+D b_w$ for every primary $a$ and every occurrence $w$, with fixed $0\le\kappa<1$ and $D\ge1$. The theorem states a sufficient count fraction depending on $\kappa$. The inequality on heights is only imposed in this direction.

The remaining hypothesis restricts displaced heights close to the interval. A fixed number of bands whose largest and smallest heights have ratio $n^{o(1)}$ suffices. The theorem also permits height depths approaching a compact set of length zero, such as the middle-thirds Cantor set, and separate cones without a restriction on the number of heights. See Section 1 for the full quantifiers.

## The argument

- Section 2 uses all the original complex roots to estimate how many entries must lie between two points where the product becomes large at small height. The estimate uses the local count comparison.
- Sections 3–4 pair many displaced entries within a band or cone. Figure 1 shows how to handle a remaining entry. A nearby auxiliary position or a group of actual primary entries represents its contribution.
- Section 5 applies the signed comparison of the companion study *Sharp balanced factorization for complex zeros at different heights*, which builds on [the proof for real roots](https://github.com/nazeeh111/open-physics/blob/dd9ac5686bf2c7ac6b6587b24c5bfec07a1c3728/problems/parallel-qsp/tradeoffs/realroots/realroots.pdf).
- Section 6 compares the hypotheses with the companion manuscript and with the variable lower bound in [How root heights affect balanced polynomial factors on an interval](https://github.com/nazeeh111/open-physics/blob/86a0f1f026dab8c5099d2afca223111478612ebb/problems/parallel-qsp/paper/lift.pdf). A family satisfying the local count condition would require multiplying some clearances by at least order $\sqrt n$ in that test. The final example explains a limitation of the method for general complex lists.

The auxiliary positions occur only in the proof. The final allocation uses the original polynomial.

## Check a finite input

Use Python 3.12 and its standard library here, or inside `anc/` in the extracted archive.

~~~sh
python3 -BSO software/boxes.py cases/bands.json
python3 -BSO software/boxes.py cases/nested.json
python3 -BSO software/boxes.py cases/varied.json
~~~

The [checker](software/boxes.py) accepts a JSON object with exactly five fields. Coordinates, heights and scalar parameters may be integers or quoted rational numbers.

| Field | Meaning |
|---|---|
| `kappa` | Slope parameter in $[0,1)$ |
| `D` | Height multiplier at least one |
| `primary` | Rows `[t,b,count]` with $b\ge0$ |
| `displaced` | Rows `[t,b,count]` with $b>0$ |
| `bands` | Positive integer limit for the height summary |

Counts are positive integers. The program checks the height inequality and a sufficient dyadic box test for the local count inequality. It also returns intervals minimizing total log width for the prescribed number of bands, without excluding cones. It does not compute the optimal partition. The asymptotic conditions on heights concern a sequence of inputs.

| Example | Degree | Outcome |
|---|---:|---|
| [Real primary list](cases/bands.json) | 76,804 | [Passes](cases/bands-answer.json) with exactly 19,200 primary entries per displaced entry |
| [Nested requests](cases/nested.json) | 19,202 | [Fails the box test](cases/nested-answer.json) because two requests need a total of 38,400 entries and share only 19,200 |
| [Different primary heights](cases/varied.json) | 205,720 | [Passes](cases/varied-answer.json) with $\kappa=1/2$, $D=2$ |

A failed box test leaves the weighted count comparison undecided. Section 7 proves that the nested example itself satisfies the weighted count comparison despite failing this test. A well-formed input exits with status zero for either geometric outcome. Read `passes_sufficient_test` in the JSON response. Invalid input exits with status two.

## Reproduce

~~~sh
python3 -BSO software/check.py
python3 -BSO software/plot.py
~~~

The [finite checks](software/check.py) exercise the count comparison, pressure estimates, chord examples, sweeps and band choices. The [plot program](software/plot.py) certifies all 242 plotted points in Figure 2 and the stated analytic tail estimate for the example. Use its `--write` option to regenerate the coordinates. The general proof is analytic.

From the extracted source root run `pdflatex -no-shell-escape displaced.tex` three times. In the checkout `python3 -BSO build.py` checks the source archive and recompiles it. Add `--match` for byte comparison with the existing PDF using the same TeX release and fonts. The option `--write` creates the PDF and archive after two clean builds agree.

This research draft was prepared with AI assistance. The checks documented here are internal. External peer review remains separate.
