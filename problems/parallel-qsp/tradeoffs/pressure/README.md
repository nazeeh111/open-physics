# Five logarithmic moments for polynomial factorization at four complex sites

Given a polynomial $Q$ and an integer $k\ge2$, distribute its roots among $k$ factors whose degrees differ by at most one. Let $\mathcal K$ be the least product of their maximum magnitudes on $[-1,1]$ divided by the maximum magnitude of $Q$ there. The paper gives a bound uniform in the degree, the root locations and $k$.

For each distinct root $z_i$ of multiplicity $m_i$, choose $0<|a_i|\le1$ with $2z_i=a_i+a_i^{-1}$. The moments are $b_j=\sum_i(m_i/k)\operatorname{Re}(a_i^j)$. Equivalently, use the rescaled cosine coefficients of $\log|Q(\cos\theta)|$ in Section 1. Write $B_d=\max_{1\le j\le d}|b_j|$.

* With at most four distinct complex roots, $\log\mathcal K\le C k(1+B_5)$ for an absolute constant $C$.
* For any $s\ge2$ with at most $s$ sites and at most one nonreal site, the bound is $C_s k(1+B_{2s-3})$. In particular it applies with at most one site outside $[-1,1]$.
* Section 10 gives restrictions on possible counterexamples in the remaining complex case and a conditional construction. It leaves the general case of five or more sites open.

## Three examples

In Figure 1 the first five moments stay bounded as the sixth grows in magnitude. The best ratio is exactly one. In Figure 2 two pairs escape to zero in disk coordinates. A phase jump at the third pair leaves all four maxima intact. Figure 3 shows where the greatest peaks of a symmetric configuration switch between the interior and the endpoints.

Use CPython 3.12 with its standard library. Run from the directory containing `software/`, called `anc/` in the source archive.

```sh
python3 -BSO software/examples.py
```

This checks the identities in the examples, including a strict height comparison for Figure 2, the two marked systems in Figure 3 and 1,028 rational symmetric systems at ten contraction factors each. The plots illustrate the analytic formulas. The proofs use the formulas directly.

## Reproduce the sign calculation in Section 9

The unmarked sites in the four-site proof give three conjugate pairs of disk nodes. There are four possible peaks. In the asymmetric case we show that the endpoint heights differ and that the two interior heights differ. At most two peaks can then share the greatest height. The first command below proves the polynomial inequalities in Lemma 9.2 used for these comparisons.

```sh
python3 -BSO software/box_check.py
python3 -BSO software/box_tests.py
```

The first file runs by itself. It contains the polynomial coefficients and the full subdivision rules. A successful run prints

```text
Verified the trace bounds, J > 0 and both strict sign tests.
Box visits 6629, accepted u intervals 35, maximum u depth 7.
```

The second program builds multiplication matrices for the real coordinate and the squared radius, then expands the determinant. It compares all 24 polynomials coefficient by coefficient, exercises four exact examples, checks the basis conversion and subdivision, and rejects 20 negative controls. It then proves the signs by a second cover. To run the second derivation and cover without importing the first file, use

```sh
python3 -BSO software/box_tests.py --independent
```

A failed check raises an exception and exits with nonzero status. The calculations use exact integers and fractions. They remain active under Python optimization. No input data files or third-party libraries are needed.

## Reading the proof programs

Section 9 reduces the three unmarked conjugate pairs to coordinates $u,X_0,Y_0$ in the closed box $[0,151/125]\times[0,1/5]\times[0,3]$. The matrix $M$ of multiplication by the squared radius has eigenvalues at most one.

* The first three polynomials are the trace coefficients minus their stated lower bounds, and the positive denominator $J_0$.
* Nine more polynomials are negatives of principal minors of $I_3-M$ or sums of such minors. If any is strictly positive everywhere in a box, that box cannot represent valid sites.
* One polynomial gives the endpoint comparison. It must be positive.
* The remaining eleven coefficients describe a quadratic and two cubics. Fix any admissible point and any nonnegative phase parameter $\alpha$. At least one of the three values must be positive. The choice of polynomial can change with $\alpha$.

In `box_check.py`, the symbols `J`, `V`, `Z`, `B`, `W`, `h`, `g` stand for the paper's $J_0,V_0,Z_0,B',W_0,\widehat h,\widehat g$. The three lists in `positive_piece` are scaled Bernstein coefficients in $\omega=\alpha/(1+\alpha)$. The first program bisects intervals. It checks the full closed range including both ends. The 6,629 box visits include squares visited during unsuccessful attempts before refining $u$.

The second program uses a determinant in the unnormalized polynomial basis. It maps $t\ge0$ to an interval by $(a+ct)/(b+dt)$ and clears the positive denominator. Positive power coefficients prove positivity on the interval. The leading homogeneous coefficient handles the infinite endpoint. The program refines $u$ by thirds and splits the positive $\alpha$ axis at mediants. It accepts 60 intervals in $u$, with 3,445 infeasible squares and 3,146 squares certified directly. These counts are for the accepted intervals. It checks exact coverage by adding the areas of all accepted leaves and the lengths of the accepted intervals.

The paper gives the analytic steps connecting the signs to the norm bound, including the symmetric case. These checks verify the finite calculation. The bound in Theorem 1.1 does not give a numerical value of the constant.

## Building the paper

Run pdfLaTeX three times on the main file, `pressure.tex`. In a checkout, use `python3 -BSO build.py --match` with a matching TeX installation to check the source archive and PDF byte for byte.
