# Balanced factors with one exceptional root and a distant background

[Read the paper](distance.pdf) · [LaTeX, software and Lean sources](arxiv/distance.tar.gz) · [Sorting guide](README-sort.md) · [Formal proof and replay](lean/README.md)

A polynomial can be small precisely where one of its factors is large. With all norms taken on the real interval $[-1,1]$, the cost of a split $P=P_1\cdots P_k$ is

$$
 K=\frac{\prod_j\|P_j\|}{\|P\|}.
$$

It equals one exactly when the factors attain their maximum magnitudes at a common point. The paper chooses how to assign the roots, counting repeated occurrences separately. It studies two different classes of polynomials.

## One exceptional root

For degree $n=m+1$, designate one root whose distances from both endpoints are at least $d$, where $0\le d\le1$. Every other root must be at distance at least $H\ge1$ from the interval. Write $W$ for the supremum of the minimum cost under these conditions.

With two balanced factors the worst cost is comparable, up to absolute factors, to

$$
 \max\left\{\min(1+n/H^2,1/d)^{1/2},\ (1+n/H^4)^{1/4}\right\}.
$$

At $d=0$ use $1/d=+\infty$. When $d=1$, the interior peak ceases to force growth once $H$ reaches $n^{1/4}$. At $d=0$ the corresponding distance is $n^{1/2}$. Figure 1 shows these powers. The earlier [one-occurrence theorem](https://github.com/nazeeh111/open-physics/blob/480ebd7b29bdf32aa3e137da38c51f2efd0a798f/problems/parallel-qsp/tradeoffs/duality/intro.tex) treats a broader class for a small fixed distance cutoff. Our class at $H=1$ is a subclass of that setting.

For $k$ balanced factors use $t=\lceil n/k\rceil$ and $s=k$. Alternatively impose only the common degree cap $t$, with $kt\ge n$ and $s=\lceil n/t\rceil$. Write $p=(t-1)/m$, $\gamma=1-p$ and $E_j=1+m/H^j$. With division by zero interpreted as infinity in a cutoff, put

$$
 A=\max\{\min(E_2,1/d),\,\sqrt{E_4},\,\min(\sqrt{E_2},1/\sqrt p),\,\min(E_1,1/d,1/p)\}.
$$

Theorem 1.1 gives $A^\gamma/512\le W\le1024 A^\gamma\exp(34s/H)$. The lower examples also prove that $1+\log W$ is comparable with $1+s/H+\gamma\log A$ without any restriction on the growth of $s/H$. The numerical constants are sufficient bounds.

A secondary maximum at the right endpoint can make proportional counts expensive. In the family of Section 6 with $r=2^{44}$, the proportional cost is about 2,048. The rounded correction gives about 1.414214. An interval of integer transfers gives cost exactly one. The software encloses all stationary points over the real interval and certifies the two ends of each integer interval and their outside neighbors.

## Several markers near one endpoint

Theorem 7.1 uses a different geometry. Let $r$ be the number of marker occurrences, $n\ge6r$, and $s=n/r$. Each marker is within $1/(8s)$ of $-1$. An ordinary root $z$ has real part in $[0,1/2]$, imaginary part of magnitude at most one and gain $\beta_z=|-1-z|/|1-z|\le s^{1/(s-1)}$. Sort the ordinary gains in increasing order. For **common cap** $Q$ with $k\ge r$ and $kQ\ge n$, the exact minimum is the product of the first $\max(0,n-rQ)$ gains. The empty product is one. Unequal caps and prescribed degrees have their own conditions in Theorem 7.1.

For example, two markers and eleven ordinary roots with gain $9/7$ fit in three slots of degree at most six. One ordinary root remains outside the marked slots and the exact cost is $9/7$. Raising the cap to seven lets the two marked slots take every root and the cost falls to one. Figure 3 and the threshold data illustrate the same assignment.

The [sorting guide](README-sort.md) gives the input format, permitted caps, examples and certificate checks. The normalized linear factors are returned as products of root occurrences. The program can operate on repeated roots without expanding the polynomial. The [Lean development](lean/README.md) proves the geometry and attained sorted minimum for assignments of complex root lists. Conversion from arbitrary polynomial factorizations to occurrence assignments uses unique factorization outside Lean. The distance law and the analysis of the secondary maximum are mathematical proofs. The norm ratios do not give lower bounds on other quantum measurements.

### Where the sorting rule applies

If every cap is at most $\lceil n/r\rceil$, ties are allowed. For example, when $n=49$ and $r=8$, seven slots of cap seven force the prescribed degrees $7,\ldots,7$. This is covered by the prescribed degree case. The argument reducing a larger common cap requires at least $r$ slots. Section 7 shows what can go wrong with fewer slots, or with an oversized prescribed degree, using three markers and 261 identical ordinary roots.

Python limits the length of decimal integer conversions. That limit applies to the input and the integers printed in the certificate, including the numerator and denominator of each squared gain. For example, at $a=10^{-2200}$ and height zero the denominator of $a$ has 2,201 digits, but the reduced numerator of the squared gain is $(10^{2200}+1)^2$ with 4,401 digits. Both programs reject that conversion with the 4,300-digit default tested on Python 3.12.16. For this trusted example both passed with the process option `-X int_max_str_digits=5000`. A conversion error gives no mathematical conclusion about feasibility or cost.

## Reproduce the examples

Run the following from this directory, or from the ancillary directory after unpacking the source archive. Python 3.12 and its standard library suffice. The optional search recovers all four integer transitions in each row of Table 2.

~~~sh
python3 -BSO software/calibration.py
python3 -BSO software/secondary.py
python3 -BSO software/secondary.py --search
python3 -BSO software/test_sort.py
python3 -BSO software/check_sort.py cases/ordinary/distinct.json cases/ordinary/answers/distinct.json
~~~

The first program checks all four parameter brackets in Table 1, the exponents in Figure 1 and both counterexamples to extending the sorting rule. The secondary maximum test verifies the reported finite examples, including both balanced degree choices. The sorting tests regenerate the supplied certificates, exhaustively compare 769,930 assignments on nine small inputs, and check interval maxima by rational Bernstein subdivision. See [expected results](cases/ordinary/checks.txt). The Lean replay requires the pinned Lean and Mathlib versions in the [proof guide](lean/README.md).

## Build

In the checkout, the following command validates the archive against the member list and compares the rebuilt PDF byte for byte using the matching TeX installation. Omit the flag to verify compilation without requiring identical output bytes.

~~~sh
python3 -BSO build.py --match
~~~

The maintainer option --write recreates both outputs after the bundled build and a separate TeX-only build agree. In the archive, the LaTeX files are at the top level and the software and supporting materials are under anc/. Run pdfLaTeX on distance.tex three times with shell escape disabled. All plots are native TikZ. No program needs to run to typeset the paper.
