# How many trials does parallel quantum signal processing need for a spectral window?

A trial reports a sign from a cycle test. It can also report whether every local filter passed. This paper asks how much accuracy is lost when failure hides the sign. It also asks whether repeatedly using the best single-trial allocation is sufficient.

**The finite example uses four slots of degree sixteen.** For an error of at most $0.01$ with failure probability at most $0.05$, signs alone suffice in **1,980,937 trials**. If every slot must get one endpoint root and a failed trial hides the sign, at least **9,147,605,078,190 trials** are necessary in worst-case expectation. The ratio exceeds **4.6 million**. The estimator using only signs can omit the local polynomial measurements.

## Run the certificate

Use Python 3.12 and the standard library. Run from this directory or from `anc/` in the extracted source archive. No data downloads, optional packages or random seeds from the environment are needed. The `-BSO` flags disable bytecode writes, site packages and assertions. The checks remain active under optimization.

~~~sh
python3 -BSO software/finite.py
python3 -BSO software/finite.py --negative 118000
python3 -BSO software/figures.py
~~~

The first command recomputes all five pairs of bounds. The second also evaluates a histogram. The last checks the trial count table and plots against the source. It requires the adjacent TeX files or the standard archive layout.

| Data from each trial | Allowed allocations | Necessary in worst expected trials | Sufficient fixed trials |
|---|---|---:|---:|
| Joint success and sign on success | Separate | 9,147,605,078,190 | 52,383,689,825,805 |
| Joint success and sign on success | All | 197,731 | 1,188,015 |
| Joint success and every sign | Separate | 315,394 | 1,980,937 |
| Joint success and every sign | All | 96,089 | 1,188,015 |
| Every sign, success bit ignored | Either | 315,394 | 1,980,937 |

The numbers on the left apply even if the strategy randomizes, chooses the next allocation after seeing earlier outcomes and decides when to stop. The numbers on the right are sufficient counts for particular estimators. Each row brackets both minimax criteria. The intervals for the last three rows overlap. These calculations do not establish a strict ordering of their costs.

With a failed trial hiding the sign, lifting the separate allocation restriction reduces the minimax trial count by a factor above **7.6 million**. Four copies of the state are used in each trial. The sufficient counts are **4,752,060 copies** for the paired payoff and **7,923,748 copies** for the sign-only estimator. The direct instrument with the local filters presumes additional access to a signal encoding of the unknown state. We do not charge for building that encoding. The results concern classical observations of this instrument, with ideal operations. They do not bound the cost of unrestricted quantum measurements, approximation by another polynomial, hardware, gate synthesis or a different oracle.

### What the example estimates

For an even width $k$ and integer degree cap $q\ge2$ the response and trace are

$$
 p=(1-1/q)^{q-1}/q,\qquad R(x)=\left(\frac{x^{2q-2}(1-x^2)}{p}\right)^k,\qquad
 T=\operatorname{Tr}(\rho^kR(\rho)).
$$

Each slot holds a degree-$q$ polynomial. The squared product on the real line must equal $R$. The amplitudes before scaling have $k(q-1)$ roots at zero and $k/2$ at each endpoint. A separate allocation puts one endpoint root into every slot. A paired allocation puts one of each endpoint in half of the slots and fills all other positions with zero roots.

The ideal cycle test has sign mean $P=\operatorname{Tr}(\rho^k)$. For the sign-only example $k=4$ and $q=16$, let $v$ be the fraction of negative signs clipped to $[0,1/2]$. With $\widehat P=1-2v$, output

$$
 g(\widehat P)=\widehat P^{31}(1-\sqrt{\widehat P})^4/p^4 .
$$

For **118,000 negative signs out of exactly 1,980,937**, the outward interval for the estimate is $[0.880334971372,0.880334971373]$. These are illustrative counts. The interval bounds the value computed from the histogram. Sampling uncertainty concerns the different question of how far that value can be from the unknown trace. The proof allows $10^{-11}$ for reporting the estimate, so either endpoint has the stated accuracy guarantee when the observed histogram comes from the specified experiment.

Use `--negative` only with this fixed total and with signs recorded even on failures. An omitted sign cannot be treated as positive. The program rejects negative counts and counts exceeding the total. It cannot verify the experimental preparation, independence, sign acquisition or completion of all trials.

### How the finite certificate works

[finite.py](software/finite.py) uses integers and rational numbers throughout.

1. Three pairs of binary spectra have target gaps greater than $2/100$. For each relevant pair the script bounds the relative entropy of each allowed action using a more informative probability law with rational entries. Its common random map keeps a success with an allocation-dependent probability, sending the rest to failure. The original probabilities are recovered on both hypotheses. The check includes all nine multisets of four admissible rows. A change of measure at a stopping time gives the necessary counts.
2. For the separate and paired upper counts the spectrum can be reduced to two eigenvalues. The checker forms both marginal products in $z=(2x-1)^2$. It certifies one derivative crossing by the coefficient signs after a fractional linear change of variable. After 180 exact bisections the two moment bounds give the same integer ceiling, even with the logarithm enclosed by a series with a proved remainder.
3. For the sign estimator, a cover by 256 closed intervals and the small-eigenvalue case prove $|T-g(P)|\le10^{-4}$ over all finite spectra. These are bounds on whole cells. Two stationary point brackets on the full interval control the squared derivative in $\sqrt{1-P}$ by 50. A binomial relative entropy bound gives the required count. The final empirical square root is bracketed on a 128-bit dyadic grid.

No large-degree approximation is used for these finite bounds.

## Further checks

Run each file separately. Every check starts from its own inputs, so after an interruption only that check needs to be repeated. The scripts do not overwrite a previous run or write results into the package.

~~~sh
python3 -BSO software/constants.py
python3 -BSO software/erased.py
python3 -BSO software/stopping.py
python3 -BSO software/exact_sign.py
python3 -BSO software/exact_probes.py
python3 -BSO software/signs.py
python3 -BSO software/curve.py
python3 -BSO software/probes.py
~~~

### Exact and interval calculations

- [constants.py](software/constants.py) checks the numerical margins of the explicit moderate-width theorem at cap 100, including the two marked-index bounds. The analytic proof supplies the inequalities and monotonicity for larger caps.
- [erased.py](software/erased.py) checks 80 erased observation laws by enumerating eigenvector indices. The affinity interval checks cover 5,392 deterministic two-trial policies. Dyadic interval powers also enclose the scaled first corrections at caps 100, 127, 256, 512, 1,024 and 4,096. The final row scan uses floating point as a diagnostic.
- [stopping.py](software/stopping.py) allows stopping after any first outcome at width four and caps two and three. Including rules which always continue, there are 7,890 deterministic policies of length at most two, of which 2,498 can stop early. Directed bounds on the log terms compare each transcript's relative entropy with a one-step upper bound times its expected duration. It imports the observation law from [erased.py](software/erased.py).
- [exact_sign.py](software/exact_sign.py) checks 40 full observation laws, six rational rotations preserving the second moment at displacements down to $10^{-150}$, and 64 comparisons of matched sign means. Equal eigenvalues retain separate indices.
- [exact_probes.py](software/exact_probes.py) checks 3,270 row and split combinations with rational spectra and 24 probe identities and inversion bounds. These test the local estimates at explicit points. The proof of a curve with equal success probability is analytic.

### Numerical diagnostics

- [signs.py](software/signs.py) enumerates 490 allocation multisets representing 4,120,144 ordered tables across widths 2 through 10 in steps of two at cap 31. Its high-precision decimal calculations include 3,276 midpoint checks and 378 fine perturbations at matched sign mean, plus transition and rank-two comparisons. The numerical search near the proposed maximizing point is illustrative. The paper proves the global reduction.
- [curve.py](software/curve.py) evaluates the slot polynomials directly and inverts the change of coordinate for the prescribed-table law. It tests 24 width and cap settings, 126 curvature samples, 348 rank-three equalizations and 96 cutoff comparisons.
- [probes.py](software/probes.py) uses the numerical curve routines to evaluate all 3,072 off-table rows across six cases and 12 expansions and inversions for the two additional tables. A residual check removes the explicitly known leading-atom term only for that diagnostic. Estimates printed from the observed ratio retain that term. At small degrees it can exceed the asymptotic error one might infer by keeping only the tail. These numerical calculations give no finite-parameter confidence certificate for the three-table estimator.
- [figures.py](software/figures.py) checks five pairs of trial bounds, both ratios in the introduction, 409 displayed profile vertices, axis markers and the positions of the trial intervals. The decimal and logarithmic plot coordinates serve only to display the formulas.

## What the general laws say

For an allowed menu of exact tables, let $A_0$ be the smallest squared norm product. Let $b_{q,n}$ be half the maximum possible separation of two target values at the same sign mean for states of rank at most $n$, taking a supremum when necessary. For fixed even $k$, sufficiently large $q$ depending on $k$, accuracy $0<\eta\le1/48$ and failure probability $0<\delta\le1/16$, both minimax criteria have the following orders. Factors depending only on $k$ and a common $\log(1/\delta)$ are suppressed.

| Observation | Trial scale |
|---|---|
| Joint success and sign only on success | $A_0/\eta^2$ |
| Joint success and every sign | $\big(\eta^2/A_0+(\eta-b_{q,n})_+^2/q\big)^{-1}$ |
| Signs alone | $q/(\eta-b_{q,n})^2$ for $\eta>b_{q,n}$ |

For signs alone at or below the threshold a uniformly accurate rule cannot even terminate almost surely at every state. The ambiguity vanishes for rank two and is of order $q^{1-k}$ for rank at least three. The paper gives an exact scalar formula for sufficiently large $q$ and the first correction to its leading asymptotic.

With signs erased on failure, the following statements allow $k$ to grow. Put $\tau=\max_{0\le x\le1}x^kR(x)$. A single eigenvalue can contribute $\tau$ and this number can be very small. The accuracy restrictions are relative to this scale.

- **Moderate widths.** At $q\ge100$, $0<\eta\le\tau/4000$ and $0<\delta\le1/16$, the scale is $A_*\tau\eta^{-2}\log(1/\delta)$ through $k\le L$. Use $A_*$ for the multiplier of the designated table. For forced separate rows $L=(2q)^{2q-3}$. If the paired table is allowed then $L=(2q)^{2q-5}$. A binary pair gives a lower bound against every permitted allocation. The proof gives numerical constants.
- **Arbitrary widths with one table prescribed.** At sufficiently large $q$, rank bound at least three, $0<\eta\le10^{-4}\tau$ and the same confidence restriction, replace $\tau$ in that trial scale by $\Sigma_\eta$. This is the largest rescaled success probability for a binary state whose leading atom contributes at least $2\eta$. The restriction matters at very large widths.
- **Changing tables.** For any fixed $D\ge1$ and large enough $q$ depending on $D$, allow $k\le q^D L$ in the paired regime. Set $\kappa=k/L$, $\chi=\eta/\tau$, $\alpha=kE(\widehat u)$ from the paper, and $\gamma=(1-\log 2)q/2+3\log q$. Under the preceding rank and accuracy assumptions the moderate trial scale times $\exp(\min(\alpha,\gamma))$ is a lower bound up to a constant depending on $D$. It is attained up to such a constant when $\alpha\le\gamma$, or when $\chi\ge C_D(1+\log(1+\kappa/q))^3/q$. Three predetermined tables suffice. This shows a benefit from varying the table without establishing that the choice must be adaptive.

The unrestricted table problem at much finer relative tolerances above the switch and at larger widths remains open. The asymptotic arguments are mathematical proofs. The programs provide independent finite checks and examples. This package makes no claim of a Lean verification of the statistical theorems.

## Typesetting

Compile `readout.tex` with pdfLaTeX three times, without shell escape, in the TeX source directory. The diagrams and plots use local TikZ code. In the source archive the TeX files are at the root, with this guide and `software/` in `anc/`. The proof and estimator require no network access.
