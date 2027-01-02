# Complementary correlations for a qubit and a qutrit

[Paper](paper/cover.pdf) · [LaTeX](paper/cover.tex) · [Source with all certificates](paper/arxiv/cover.tar.gz) · [Reproduce the proof calculations](checks/cover/README.md) · [Lean 4 scope](lean/Cover.md) · [Prior work](PRIOR.md) · [P2](../../RESEARCH_PLAN.md#p2)

**Computer-assisted proof in a preprint.** For every density operator on $\mathbb C^2\otimes\mathbb C^3$, including mixed states of every rank, and every pair of locally mutually unbiased projective settings, [Theorem 1.1](paper/cover.pdf) gives

```math
I(Q_A:Q_B)+I(R_A:R_B)\le S(\rho_A)+S(\rho_B)-S(\rho_{AB}).
```

The two terms on the left are classical mutual informations of separate measurement tables. The entropies on the right are von Neumann entropies. All are in bits. The bases have squared cross-overlaps $1/2$ and $1/3$ on the two respective parties. The proof allows arbitrary complex amplitudes and exact zeros.

**Verification status.** The [integer replay](checks/cover/replay-tables/README.md) passed all 1,753 rows of the unrestricted computer-assisted proof. [Open Quantum Problems](https://openquantumproblems.com/np/PN5) lists the positive solution as claimed. External peer review remains pending. A [single Lean build](https://github.com/nazeeh111/open-physics/actions/runs/53228619986/job/164836116808) proves the inequality and equality cases on 1,049 rectangles and the central triangle, including [all 481 rows of the last block](lean/certificates/CQC/ClosedRows1272To1753.lean). The [unrestricted Lean theorem](lean/PhysicalReplay.md) still has one numerical hypothesis. The [remaining calculation](lean/Table.md) for this list has 704 addresses.

**Can Alice certify the bound without knowing Bob’s state?** Yes. If her qubit eigenvalues are $3/4$ and $1/4$, their squared sum is $5/8$. The [purity theorem](lean/Current.md) applies up to $6721/10000=0.6721$ at every rank for all complementary bases. The [eight-page paper](paper/coverage.pdf) explains why the boundary is included. Pages 6–7 give an entangled example at purity $21/32$, with four zero eigenvalues and a gap strictly between $0.550629459997$ and $0.550629459998$ bits. [Lean statement](lean/certificates/current/CQC/CurrentRelease.lean) · [LaTeX](paper/coverage.tex) · [arXiv source and exact checks](paper/arxiv/coverage.tar.gz) · [Earlier 734-row result](lean/Reach.md)

**What if Alice knows only the outcome probabilities?** If the more frequent result occurs 71% of the time in each setting, the two absolute means are $0.42$ and $0.42$. This forces purity of at least $0.6764$. The last of the [fourteen maximal tests](lean/Horizon.md) covers this case. The fourteen tests together need exactly 959 of the 1,049 rectangles alongside the central triangle. [Test qubit purity](https://nazeeh111.github.io/research/cqc-2x3/#purity) · [See both bias limits](https://nazeeh111.github.io/research/cqc-2x3/#cutoffs)

**Which parts of the proof do two probabilities need?** The [thirteen-page paper](paper/selection.pdf) finds all maximal pairs of bias bounds for three successive selections and all 48 maximal points of the complete rectangle region. For example, probabilities 0.51 and 0.944 pass a test that uses just 67 rectangles and a triangle. Page 7 computes the information gap of an entangled rank-three state at these probabilities. Page 9 proves that exactly two of the original rectangles can be omitted when using the specified analytic tests. Pages 10–11 count the minimum sets shared by thirteen and fourteen bias tests. [Lean results and scope](lean/Budget.md) · [LaTeX](paper/selection.tex) · [Source and exact checks](paper/arxiv/selection.tar.gz)

**Earlier verification on 599 rectangles.** The [nine-page proof](paper/purity.pdf) starts with two probabilities and gives a test that needs only the two eigenvalues of the qubit. Page 6 explains why the cutoff includes equality. Page 8 works out an entangled rank-two state with a gap between 0.231257734543 and 0.231257734544 bits. [Formal proof and checks](lean/Radial.md) · [LaTeX](paper/purity.tex) · [arXiv source](paper/arxiv/purity.tar.gz)

**New to the proof?** The [six-page illustrated guide](paper/reader.pdf) starts with two measurement tables you can check by hand. Page 3 plots the smallest gap as the coherence changes. [Move the slider in Figure 1](https://nazeeh111.github.io/research/cqc-2x3/#worked-example) to see the second table change and follow the gap in bits. Page 5 maps the proof regions and explains what happens at zero eigenvalues. [LaTeX](paper/reader.tex) · [Source and example check](paper/arxiv/reader.tar.gz)

**Can the same tables hide different amounts of information?** Two rank-two states can agree on all twelve probabilities while their quantum mutual informations differ by more than **0.279225257 bit**. The [illustrated paper](paper/verification.pdf) gives the entire gap interval for two qubit signals paired with fixed nonorthogonal qutrit labels. The [Lean proof](lean/Preparation.md) allows mixed signals and certifies the rank-two comparison. A separate analytic argument proves a sharp two-thirds bound. [See both curves](checks/preparation/README.md) · [LaTeX](paper/verification.tex) · [Source and exact checks](paper/arxiv/verification.tar.gz)

**What more does the theorem say?** Write $I_Q,I_R$ for the two measured mutual informations. The [formal statement in bits](lean/certificates/extended/CQC/ExpandedRelease.lean) gives a gap of at least $10^{-10} I_Q I_R$ without a numerical hypothesis. The [larger region](lean/Reach.md) can certify particular measurements even when the purity test is inconclusive. The [previous endpoint](lean/Selection.md#why-the-first-omitted-corner-is-allowed) remains available for comparison.

The [seven-page paper](paper/rows.pdf) illustrates the first 327 rectangles and works through an entangled example. Its [proof guide](lean/CheckedRows.md) explains the earlier purity test. A [26-row subcover](lean/Filled.md) has a separate replay. Section 8 of the [fixed-data paper](paper/verification.pdf) follows one rank-two state through a change of basis, from a strict gap to equality. [Try both measurements](https://nazeeh111.github.io/research/cqc-2x3/#basis-choice) · [Exact Lean example](lean/Band.md) · [Illustrated source and checks](paper/arxiv/rows.tar.gz)

**Where to look in the paper.** Figure 1 on page 3 compares both tables with the gap in bits. Figure 2 on page 6 locates the three types of rectangle. Figure 3 on page 27 enlarges a single slice and shows exactly where the supporting-plane argument takes over. The [figure check](checks/cover/recheck/figures.py) reads the same closed intervals as the proof verifier.

## Check all six ranks

From this directory, run one small check with Python 3.10 or later. It uses only the standard library.

~~~sh
python3 -IB checks/cover/examples.py
~~~

The [program](checks/cover/examples.py) checks the bases, probabilities and entropies for one state of each rank from 1 to 6. The first state has an empty measurement column. A final pair of states tests what changes when a zero eigenvalue becomes positive but smaller than $2^{-100}$. The last line should read `10^32 times the gap decrease in 311 312`. These examples check conventions. The [proof calculation](checks/cover/README.md) covers the continuum of states.

## Further results

**A test using one measured table.** The [seven-page note](paper/price.pdf) bounds the unknown second table using a dephased reference. It gives certified gaps for entangled families of every rank. [Lean proof of the bound](lean/Transport.md) · [LaTeX](paper/price.tex) · [Source and verifier](paper/arxiv/price.tar.gz)

**What if one qubit outcome is much more likely?** The [12-page illustrated paper](paper/readout.pdf) finds the most that Bob can learn from the more biased measurement. Figure 1 shows the two conditional states that attain the limit. Figure 2 explains why the optimal direction changes very close to the edge of the disk. Page 7 gives an entangled rank-two example with an empty column and four exact zero eigenvalues.

For the two complementary settings, let $I_X,I_Z$ be their classical mutual informations in bits and $G$ the quantum mutual information minus their sum. Let $s$ be the sum of the squares of the two qubit means, using scores $\pm1$. Theorem 6 gives $G\ge 3.64\cdot10^{-14} I_X I_Z$ for every state and $G\ge10^{-10}I_XI_Z$ when $s<0.851$. The single-readout maximum is sharp. The product coefficients are lower bounds. [Explore the sharp bound](https://nazeeh111.github.io/research/cqc-2x3/#biased-readout). [Lean proves sharpness](lean/Readout.md) for the single measurement and reduces these gap bounds to the original finite check. [LaTeX](paper/readout.tex) · [Source, data and checks](paper/arxiv/readout.tar.gz)

**How much information survives a qubit measurement?** The [illustrated paper](paper/measurement.pdf) shows that two detectors of equal sensitivity at the center of the Bloch ball can have different optimal information fractions. At $d=1/2$ the full range is $1/2$ to $2/3$. [Lean verifies the sharp uniform bound](lean/POVM.md). In the qutrit application let $X$ denote one qubit measurement, $R$ its matched qutrit measurement and $Q$ the other qutrit measurement. If the two qutrit matrices conditioned on $X$ have the same isolated ray in the $Q$ basis, then $I(X:Q)+3I(X:R)\le 2I(X:B)$. The gap is at least $I(X:B)/3$, where $I(X:B)$ is Bob's Holevo information before measuring. Pages 19–20 give entangled examples of ranks five and six with identical measured tables. [LaTeX](paper/measurement.tex) · [Source and checks](paper/arxiv/measurement.tar.gz)

**Can both settings carry information near equality?** The [three-column paper](paper/columns.pdf) shows how the two measured mutual informations constrain one another. If both qubit readouts are fair, the gap in bits is at least $4\cdot10^{-7}$ times their product. If both signed means have magnitude at most $1/5$, the coefficient is $10^{-10}$. Lean proves both estimates at every rank. Figure 1 explains the choice between columns, and page 11 gives a rank-changing example with two fixed tables. [Lean proofs and replay](lean/Columns.md) · [LaTeX](paper/columns.tex) · [Source and checks](paper/arxiv/columns.tar.gz)

**How close is a state to equality?** The [illustrated paper](paper/rigidity.pdf) proves that a state with gap $G_2$ bits lies within $10^5 G_2^{1/4}$ of a product or a classical record in the full trace norm. The exponent is optimal. When both marginals are diagonal in one measured setting, a six-cycle gives a separate sharp estimate. Figure 1 compares two gaps with the same observed tables. [Lean coverage and reproduction](lean/Rigidity.md) · [LaTeX](paper/rigidity.tex) · [Source and checks](paper/arxiv/rigidity.tar.gz)

**What can the same two tables hide?** With all twelve cells fixed close to $1/6$, the [fixed-table paper](paper/fiber.pdf) realizes every gap from 0.0002 to 1.96 bits at each rank from two to six. Figure 1 follows one family with uniform probabilities. [Formal coverage](lean/Fiber.md) · [LaTeX](paper/fiber.tex) · [Source and checks](paper/arxiv/fiber.tar.gz)

**A sharp gap for three orthogonal pairs.** The [illustrated paper](paper/trine.pdf) shows how three equally spaced qubit states arise from a qutrit measurement. It gives a sharp gap at fixed coherence, with entangled examples of full rank. [Proof and Lean coverage](lean/Trine.md) · [LaTeX](paper/trine.tex) · [Source and checks](paper/arxiv/trine.tar.gz)

**When one qubit measurement is fair.** The [stability paper](paper/axis.pdf) derives a quantitative bound without subdividing the qubit means. It gives entangled examples of ranks five and six with the same measured tables as a separable state. [Proof and Lean coverage](lean/FairStability.md) · [LaTeX](paper/axis.tex) · [Source and checks](paper/arxiv/axis.tar.gz)

## When does equality hold?

Products give equality. Every other equality state has the following form, up to exchanging the settings. Let $Z$ be the difference of the qubit projections for $Q_A$ and $\tau=\rho_B$. Then

```math
\rho=\tfrac12(\mathbf1\otimes\tau+Z\otimes\tau E),
\qquad E=E^*,\quad -\mathbf1\le E\le\mathbf1,\quad E\tau=\tau E,
```

where $E$ is diagonal in $Q_B$. The $Q$ table recovers all of $I(A:B)$ and the $R$ table has zero mutual information. Coherences in $\tau$ within a repeated eigenspace of $E$ are allowed.

For the quantitative statement, order the two absolute qubit means as $0\le x\le z$, using outcomes $\pm1$. Write $a^2,b^2$ for the variances of the corresponding conditional means given the matched qutrit outcomes. Let $G_2$ be the right side of the inequality minus the left. Theorem 1.2 and Corollary 8.3 give

```math
G_2\ \ge\ \frac{10^{-14}}{\ln 2}(z^2a^2+x^2b^2),\qquad
G_2\ \ge\ \frac{\lambda}{1+\lambda} I(A:B),\qquad
\lambda=10^{-14}x^2(1-z^2).
```

If both means are nonzero, every nonproduct state has a strictly positive gap. Empty columns contribute zero because the conditional second moment times the column probability is bounded by that probability.

## How the proof covers the continuum

Measuring one setting cannot reveal more information than the original state contains. Applying that fact separately to the two settings would count the same information budget twice. To bound the sum, the proof keeps track of what Bob loses when he measures the qutrit.

Page 4 of the [guide](paper/reader.pdf) writes the gap as a sum of three terms. Two are losses of information and are always nonnegative. The third compares a function of the average qubit state with its values on the conditional states. It can be negative, even with just two conditional states. The key estimate shows that the two losses together cover any such shortfall.

Using both orders of measurement gives one inequality for numbers in a disk and matrix inequalities for the qutrit. Only the two **unconditional** qubit means determine which tests to use. The conditional means still range over the whole disk.

- The axes, the square $z\le 1/5$ and the cap $z\ge 1999/2000$ have separate estimates.
- In the middle, 1,753 closed rectangles and a supporting-plane argument cover the sorted disk. Exact Gram matrix identities and interval bounds certify the inequalities throughout each rectangle. No state or conditional probability is rounded to a nearby grid point.
- Smoothing with $\rho_A\otimes\mathbf1/3$ keeps the qubit marginal fixed. Entropy and the conditional second moments extend continuously to the boundary. A pure marginal forces a product.

The [verification guide](checks/cover/README.md) describes the computer-assisted proof in the paper. In the [Lean development](lean/Cover.md), the sign and equality cases hold at every rank for a [fair readout or the supporting-plane region](lean/Sector.md) and for [both closed regions](lean/Regions.md), $z\le 1/5$ and $z\ge1999/2000$. The [support formulation](lean/Support.md) states the bound with the two overlap constants and explicitly excludes zero masses from the logarithms. Regenerated integer proofs cover all ten [small-square comparisons](lean/SquareProof.md) and both [cap endpoints](lean/CapProof.md).

The [all-rank implication](lean/Tiles.md) combines the [information estimates](lean/Information.md), [two trial orders](lean/Trials.md) and [coefficient reductions](lean/Comparisons.md). The [combined replay](lean/Archive.md) proves the equivalence between the tests on 5,421 visits and those on 1,753 records. The [discrete checks](lean/RectangleChecks.md) cover all 33,504 signed moment matrices, the auxiliary costs and the pivot and deletion conditions. Lean also proves all [77 fixed comparisons](lean/FixedComparisons.md). The [regional theorem](lean/Filled.md) gives the sign, equality cases and both product and relative bounds at every rank on [26 closed rectangles](lean/filled-regions.svg). The [unrestricted Lean statement](lean/certificates/CQC/GlobalRelease.lean) requires a proof that the [finite table](lean/Table.md) passes. Independent integer calculations passed all 100,944 matrix controls and all 3,226 disk directions. The [1,049-row proof](lean/Current.md) and [residual equivalence](lean/certificates/current/CQC/CurrentRows.lean) leave 704 rows in this calculation. External peer review of the preprint is pending.

[Open Quantum Problems, PN5](https://openquantumproblems.com/np/PN5) lists the result as a claimed positive solution. Its [catalogue review](PRIOR.md#catalogue-review-26-december-2026) reports a full replay of the archived verifier and a separate numerical comparison. The review concerned the 24 December version.

## Earlier papers and certificates

The earlier papers give stronger bounds on some subsets and explore other choices of data. Their statements, source archives and checks remain available. The uniform excess bound of $1/300$ bit in the [bias paper](paper/biases.pdf) is superseded by Theorem 1.1 above. The [limitation in that paper](checks/biases/README.md) illustrates why a proof must use more than the two conditional laws and their common mean. Some incompatible laws would give a negative lower estimate even after optimization.

The [purification](paper/lift.pdf) and [joint spectral](paper/tail.pdf) estimates use different data. The [odd trial paper](paper/odd.pdf) already covers every rank when both binary probabilities are between $3/8$ and $5/8$. The [history of the approaches](ROUTES.md) explains the earlier restrictions.

[Fixed qubit marginal (PDF)](paper/complementary.pdf) · [TeX](paper/complementary.tex) · [Bundled source and certificates](paper/arxiv/complementary.tar.gz) · [Exact checks](checks/README.md) · [Lean 4](lean/README.md) · [Search and controls](experiments/README.md) · [Prior results](PRIOR.md) · [Problem statement](../../RESEARCH_PLAN.md#p2)

[Sharp information exclusion for two qutrit bases (PDF)](paper/exclusion.pdf) · [TeX](paper/exclusion.tex) · [Bundled source and certificates](paper/arxiv/exclusion.tar.gz) · [Exact checks](checks/exclusion/README.md)

[Hellinger distance and an entropy remainder for two qutrit measurements (PDF)](paper/roots.pdf) · [TeX](paper/roots.tex) · [Bundled source and certificates](paper/arxiv/roots.tar.gz) · [Exact checks](checks/roots/README.md) · [Lean 4](lean/Roots.md)

[Complementary correlations with small conditional signals (PDF)](paper/signals.pdf) · [TeX](paper/signals.tex) · [Bundled source and certificates](paper/arxiv/signals.tar.gz) · [Exact checks](checks/signals/README.md)

[A bias threshold for qubit–qutrit complementary correlations (PDF)](paper/biases.pdf) · [TeX](paper/biases.tex) · [Bundled source and certificates](paper/arxiv/biases.tar.gz) · [Exact checks](checks/biases/README.md) · [Lean 4](lean/Biases.md)

[Complementary correlations near two fair qubit readouts (PDF)](paper/central.pdf) · [TeX](paper/central.tex) · [Bundled source and certificates](paper/arxiv/central.tar.gz) · [Exact checks](checks/central/README.md) · [Lean 4](lean/Central.md)

[Mixed moments for qubit–qutrit complementary correlations (PDF)](paper/moments.pdf) · [TeX](paper/moments.tex) · [Bundled source and certificates](paper/arxiv/moments.tar.gz) · [Exact checks](checks/moments/README.md) · [Lean 4](lean/Moments.md)

[Complementary correlations from the qutrit marginal (PDF)](paper/marginal.pdf) · [TeX](paper/marginal.tex) · [Source and checks](paper/arxiv/marginal.tar.gz) · [Exact calculations](checks/marginal/README.md) · [Lean 4](lean/Marginal.md)

[Complementary correlations near one uniform qutrit readout (PDF)](paper/balance.pdf) · [TeX](paper/balance.tex) · [Source and checks](paper/arxiv/balance.tar.gz) · [Exact calculations](checks/balance/README.md) · [Lean 4](lean/Uniform.md)

[Weighted information inequalities for qubit ensembles and complementary correlations (PDF)](paper/hidden.pdf) · [TeX](paper/hidden.tex) · [Bundled source and certificates](paper/arxiv/hidden.tar.gz) · [Exact checks](checks/hidden/README.md) · [Lean 4](lean/Hidden.md)

[Complementary correlations for separated qutrit eigenvalues (PDF)](paper/separation.pdf) · [TeX](paper/separation.tex) · [Source and checks](paper/arxiv/separation.tar.gz) · [Exact calculations](checks/separation/README.md) · [Lean 4](lean/Separation.md)

[Complex squares and information loss in two qutrit bases (PDF)](paper/square.pdf) · [TeX](paper/square.tex) · [Source and checks](paper/arxiv/square.tar.gz) · [Integer verification](checks/square/README.md) · [Lean 4](lean/Square.md)

[Complementary correlations on every qutrit plane (PDF)](paper/twin.pdf) · [TeX](paper/twin.tex) · [Bundled source](paper/arxiv/twin.tar.gz) · [Exact checks](checks/twin/README.md) · [Lean 4](lean/Twin.md)

[Mutual information under binary mixing and complementary measurements on a qutrit (PDF)](paper/flag.pdf) · [TeX](paper/flag.tex) · [Source and checks](paper/arxiv/flag.tar.gz) · [Reproduction](checks/flag/README.md) · [Lean 4](lean/Flag.md)

[A joint spectral bound for complementary correlations on a qubit and a qutrit (PDF)](paper/tail.pdf) · [TeX](paper/tail.tex) · [Source and checks](paper/arxiv/tail.tar.gz) · [Reproduction](checks/tail/README.md) · [Lean 4](lean/Tail.md)

[Complementary correlations near a pure marginal (PDF)](paper/lift.pdf) · [TeX](paper/lift.tex) · [Source and checks](paper/arxiv/lift.tar.gz) · [Reproduction](checks/lift/README.md) · [Lean 4](lean/Lift.md)

[Odd trial functions for complementary correlations on a qubit and a qutrit (PDF)](paper/odd.pdf) · [TeX](paper/odd.tex) · [Source and certificates](paper/arxiv/odd.tar.gz) · [Replay](checks/odd/README.md) · [Lean 4](lean/Odd.md)

## Three tests on the qubit means

Give the qubit outcomes values $\pm1$. Let $x,z$ be the absolute means of $X,Z$, respectively. Write $a^2=\operatorname{Var}_R(\mathbb E[X\mid R])$ and $b^2=\operatorname{Var}_Q(\mathbb E[Z\mid Q])$. These variances measure how much the predicted qubit mean depends on the qutrit outcome. The following lower bounds for the gap $G_2=I(A:B)-I(X:R)-I(Z:Q)$ apply at every rank.

| Sufficient condition | Lower bound in bits |
|---|---|
| $x,z\le 1/4$ | $(z^2a^2+x^2b^2)/(20000\ln 2)$ |
| $0.478\le(x+z)/2\le0.481$ and $\lvert x-z\rvert\le0.05$ | $(a^2+b^2)/(50000\ln 2)$ |
| $z\ge0.9995$ | $(a^2+x^2b^2)/(500\ln 2)$ |

The last test also holds with the settings exchanged. The first test extends the earlier $1/5$ square. The [stronger coefficients on smaller squares](paper/moments.pdf) still apply. Neither the third qubit coordinate nor the qutrit marginal needs a separate bound in any of these tests. When both means are nonzero, the gap vanishes exactly on product states in these regions.

The [proof](paper/odd.tex) uses an odd term in a variational estimate of the information lost on measurement. It retains the costs of both measurement orders, which can then compensate one another. The [integer certificates](checks/odd/README.md) check 15 polynomial identities. The paper gives a full-rank approximation and handles vanishing columns explicitly. [Six examples](checks/odd/matrix_examples.py) with three distinct predictions in each table include both rank-three and rank-six joint states.

## Near a pure marginal

Let $G$ be the quantum mutual information minus the two measured mutual informations in bits. Write $q$ for the smaller qubit eigenvalue, $d=1-\lambda_1(\rho_B)$ and $e=1-\lambda_1(\rho_{AB})-\lambda_2(\rho_{AB})$, with eigenvalues in decreasing order. Then $0\le e\le d$. If $d=0$ or $q=0$ the state is a product and $G=0$.

For $d>0$, [Theorem 1.1](paper/lift.pdf) gives

```math
G\ge(d-e)\log_2^+(q/d)-d\log_2 6,
```

where $\log_2^+ u=0$ for $0\le u\le1$ and equals $\log_2 u$ otherwise. Equation (28) shows the leading coefficient is sharp. For fixed $q>0$ we have $G=h_2(d)-h_2(e)+O_q(d)$ as $d\downarrow0$, with the error in (4) independent of Bob’s dimension. Here $h_2$ is binary entropy in bits.

Each row of Theorem 1.2 suffices for **strict positivity** when $d>0$. Both limits in each row are inclusive. Alice measures two complementary qubit observables. Bob may use any two finite measurements.

| Upper bound on $d$ | Upper bound on $e$ |
|---|---|
| $3q/10$ | $0$ |
| $q/5$ | $d/20$ |
| $q/6$ | $3d/20$ |
| $q/10$ | $2d/5$ |
| $q/50$ | $4d/5$ |

The [five checked examples](checks/lift/README.md) include one rank-two state with an unused measurement column and four positive definite states. All five have positive gaps.

## Joint spectrum and qutrit entropy

Order the six eigenvalues of the joint density matrix in decreasing order and let $e=1-\lambda_1-\lambda_2$. Write $M=I(Z:Q)+I(X:R)$, and let $h_2$ denote binary entropy in bits. The [joint spectral bound](paper/tail.pdf) gives, for all states,

```math
S(AB)+M-S(A)<1.370+h_2(e)-\min\{2.85e,\,2.4e+0.018,\,0.256-e\}.
```

The gap is strictly positive if the qutrit entropy is at least the right hand side. Each row gives a sufficient condition.

| Outside the largest two joint eigenvalues | Minimum $S(B)$ in bits |
|---|---|
| Zero | 1.370 |
| At most 4% | 1.50 |
| At most 7% | 1.55 |

At fixed $e$ let $C(e)$ be the maximum of the left hand side. Then $1.3692666670<C(0)<1.370$. At $e=0$, every maximizer has joint rank two and strictly positive measurement tables. As $e$ tends to zero from above, $C(e)=C(0)+h_2(e)+\gamma e+o(e)$ with $\gamma<-2$. Equation (13) gives a variational formula for this coefficient. Section 5 exhibits rank-two and full-rank states. The rank-two example that gives the lower bound has a **positive** gap exceeding $0.2078$ bit.

## Mixing a plane and a line

Fix the measurements. On a set of qutrit lines of **Haar measure greater than 0.80167**, the inequality holds for every mixture of a joint state on the perpendicular plane and a qubit state on the line. The [measure bound](paper/flag.pdf) counts line orientations.

For any block diagonal state with this splitting let $K$ denote its block. Write $p$ for the plane probability. For $M=Q,R$ let $r_i^M,s_i^M$ be the outcome probabilities conditional on the plane and line respectively. For $0<p<1$ set

```math
c_M=\min_{i:r_i^M>0}\frac{s_i^M}{r_i^M},\qquad
w_M=\frac{\log(p+(1-p)c_M)}{\log p}.
```

The gap in bits is at least $I(A:K)-w_Q I(Z:K)-w_R I(X:K)$, retaining the qubit in the first term. For example, $w_Q=1$ and $w_R\le 0.79$ suffice. Theorem 3.1 and equation (7) give the full weight test. Theorem 5.2 determines how quickly the set of orientations that can fail this test shrinks as $p$ tends to zero. The two endpoint probabilities give the plane and product cases.

For a general state, split Bob’s qutrit along any line. Write $C$ for the block between the plane and the line, and $\epsilon=\|C\|_1$ for its trace norm. One may use the same bound for the state with $C$ erased, subtracting $2(h_2(\epsilon)+\epsilon)$ bits, where $h_2$ is binary entropy. Equation (20) gives a second estimate. The [examples](checks/flag/README.md) include joint ranks five and six and a positive definite coherent state without a reducing qutrit line.

## All qutrit marginals of rank at most two

The inequality holds on every qubit–qutrit plane, for any orientation of the plane and every mixture supported there. More generally, if $\lambda_1\ge\lambda_2\ge\lambda_3$ are the eigenvalues of $\rho_B$, [Theorem 1.1](paper/twin.pdf) proves

```math
2^{1000}\lambda_3\le\lambda_2\quad\Longrightarrow\quad
I(Z:Q)+I(X:R)\le S(\rho_A)+S(\rho_B)-S(\rho_{AB}).
```

Under this spectral condition, if both qubit means $x,z$ are nonzero then equality holds exactly at product states. A joint state of rank two can still have a qutrit marginal of rank three. Restricting either qutrit basis to a plane generally gives three nonorthogonal effects, so the two-qubit theorem alone does not give this result.

Proposition 8.1 also handles states block diagonal on a qutrit plane and its orthogonal line. For block probabilities $p_i$ and qubit means $x_i,z_i$ in the occupied blocks, it suffices that $|\sum_i p_i x_i z_i|\ge |xz|$. This test allows any block weights and any orientation relative to the measured bases.

Section 9 gives mixed states of joint ranks four, five and six with three distinct conditional means in each table. The [exact checks](checks/twin/examples.py) place each gap between $0.000255715694$ and $0.000255715695$ bits while four simpler lower bounds are negative. A further positive definite example has coherence between the plane and the third eigenvector.

[A fourth-power trace bound for qubit–qutrit complementary correlations (PDF)](paper/rotation.pdf) · [TeX](paper/rotation.tex) · [Source and certificates](paper/arxiv/rotation.tar.gz) · [Exact calculations](checks/rotation/README.md) · [Lean 4](lean/Rotation.md)

## A band with no qutrit restrictions

Give the qubit outcomes values $\pm1$. Write $x,z$ for the absolute means of $X,Z$ and $y$ for the qubit Bloch coordinate perpendicular to both axes. Suppose that

```math
0.400\le(x+z)/2\le0.455,\qquad |x-z|\le0.005,\qquad |y|\le0.002.
```

At every rank the gap satisfies

```math
I(A:B)-I(X:R)-I(Z:Q)
\ \ge\ \frac{\operatorname{Var}(\mathbb E[X\mid R])+\operatorname{Var}(\mathbb E[Z\mid Q])}{500000\ln 2}
\quad\text{bits}.
```

When both $x,z$ belong to $[0.408,0.411]$ or both belong to $[0.449,0.451]$, the denominator improves to $100000\ln 2$. Throughout the band, equality of the measured sum and quantum mutual information occurs exactly for product states. The band includes $x=z=593933/1450000$ from the [obstruction for separate conditional laws](paper/biases.pdf). Here both likelihoods act on a common qutrit matrix. [Four mixed examples](checks/rotation/README.md) include exact zeros in the joint spectrum. After ordering the measurements so that $x\ge z$, Theorem 1.2 also bounds the trace exponential for two test laws when only the first satisfies the centering condition.

## A test that leaves one qutrit basis free

Fix the two qubit observables $Z,X$ and the qutrit basis $R$. The [information-loss test](paper/square.pdf) gives a lower bound on the gap for **every** $Q$ mutually unbiased to $R$.

Let $D,E$ be the positive roots of the two unnormalized qutrit states after measuring $Z$. Form their real Hilbert–Schmidt Gram matrix $G$ and its smaller eigenvalue $\gamma$. For each $R_i$ form the Gram matrix $G_i$ of $DR_i,ER_i$. For $\gamma>0$ write $\widehat h_R=\sum_i\lambda_{\min}(G^{-1/2}G_iG^{-1/2})$. Take $(a,b)=(1,1),(5,2)$ or $(2,5)$ and $L=\sqrt{a^2+b^2+2ab/3}$. In bits,

```math
\begin{aligned}
I(A:B)-I(X:R)-I(Z:Q)
&\ge I(A:R)-I(X:R)-I(Z:R)\\
&\quad+\frac{(2-\sqrt2)\gamma}{a\ln 2}
       \max\{0,a+b-L-b\widehat h_R\}.
\end{aligned}
```

Here $I(A:R)$ keeps the qubit unmeasured. Set the correction to zero if $\gamma=0$. One can exchange both measurement settings. The underlying sharp inequality is

```math
a\sum_i|\operatorname{Tr}Q_iT^2|+b\sum_j|\operatorname{Tr}R_jT^2|
\le L\operatorname{Tr}(T^*T)
\quad\text{for }\operatorname{Tr}T^2=0 .
```

Section 4.1 gives nonclassical states of ranks four and six. Equal weights leave both tests negative in either orientation. Weights $(5,2)$ certify gaps above $0.0001215$ and $0.0002143$ bits. Those lower bounds survive replacing one qutrit basis by any complement of the other. The [control](checks/square/control.py) shows why a negative test value cannot diagnose a violation.

## Separated qutrit eigenvalues

Write $s\ge t\ge u$ for the eigenvalues of $\rho_B$. Either test suffices at any joint rank.

- $3s\ge 7t$ and $t\ge 10^6u$. At $u=0$ this asks only for $s\ge7/10$. The eigenvectors can have any orientation.
- Some outcome in either qutrit measurement has probability at most $t/10^6$. The two largest eigenvalues may be equal.

Under either test the gap in bits satisfies

```math
I(A:B)-I(X:R)-I(Z:Q)
\ \ge\ \frac{7}{200000\ln 2}
\min\{\operatorname{Var}(\mathbb E[X\mid R]),\operatorname{Var}(\mathbb E[Z\mid Q])\}.
```

Here $X,Z$ have outcomes $\pm1$. If both qubit means are nonzero, the gap is zero exactly for products in these regions. The [rank-four and rank-six examples](checks/separation/examples.py) have a large eigenvalue even though **every** qutrit outcome probability is less than $7/10$. Section 7 distinguishes a failure of the metric comparison from an actual violation.

## Comparing the matched settings with other measurements

Let $M=I(X:R)+I(Z:Q)$ be the sum in the question. Exchanging the two qutrit settings gives $C=I(X:Q)+I(Z:R)$. Write $Y_0=I(Y:Q)+I(Y:R)$ for the sum obtained with the third perpendicular Pauli axis. [Theorem 1.1](paper/hidden.pdf) gives two bounds in bits for **every state**.

```math
\begin{aligned}
I(A:B)&\ge \frac{10861}{11242}M+\frac{23}{54}Y_0,\\
I(A:B)&\ge \frac{452}{525}M+\frac{4269}{22258}C+\frac{323}{718}Y_0 .
\end{aligned}
```

Any excess is at most $381M/11242$. Either $C\ge29M/40$ or $Y_0\ge2M/25$ suffices for the zero bound, strictly if $M>0$. These tests apply at every rank. For the [rank-four example](checks/hidden/controls.py) the third axis gives no information, while $C/M>0.7926$. The last rank-six example has $C/M<0.725$ but $Y_0/M>0.0804$.

The same paper finds the optimal constant when comparing the gains in qubit Holevo information from adding a coordinate to two nested lists of coordinates. [Theorem 5.1 and its sharpness proofs](lean/Hidden.md) cover the entire closed qubit ball.

## One nearly uniform readout

The bound holds when each probability in **either** qutrit measurement differs from $1/3$ by at most $10^{-6}$. There is no restriction on the other distribution. A second test in [Theorem 1.1](paper/balance.pdf) uses the conditional mean of one qubit measurement.

Write $Z,X$ for the two qubit observables with outcomes $\pm1$, paired with $Q,R$ on the qutrit. Let $\mu$ be the smallest positive probability in $Q$. The bound holds at every rank if

```math
360^2\,\operatorname{Var}(\mathbb E[X\mid Q])\le\mu\,\operatorname{Var}(\mathbb E[X\mid R]).
```

The left side uses a third measurement table, obtained by pairing $X$ with $Q$. Both tests apply with the settings exchanged. In the covered regions, if both qubit means are nonzero, equality holds exactly for products. Section 6 gives a rank-six example and two rank-four examples with exact entropy intervals. The ratio test applies in the last example even though both qutrit laws lie outside the simpler uniformity tests.

## Tests using the qutrit marginal

[Theorem 1.1](paper/marginal.pdf) gives two simple ways to prove the proposed zero bound without restricting either qubit probability.

- The qutrit purity $\operatorname{Tr}\rho_B^2$ is at most $27/80$.
- All six qutrit outcome probabilities differ from $1/3$ by at most $1/75$. In particular neither qutrit measurement needs to have an exactly uniform law.

Either condition suffices. Both include their endpoints and apply at every compatible rank. When both qubit means are nonzero, equality in the covered regions is equivalent to a product state.

The paper's two examples have a $70\%$ probability of the positive qubit outcome in both settings. The full-rank example passes the purity test. The rank-four example has qutrit purity $1/2$ and passes the probability test. Its two zero joint eigenvalues contribute exactly zero to the entropy. [Strict intervals for the gaps in bits](checks/marginal/README.md)

## A test using two qubit probabilities

If each qubit setting gives the positive outcome with probability between **40% and 60%**, including the endpoints, the proposed sign holds for every compatible state. There is no restriction on the unmeasured coordinate, conditional means or rank.

Code the qubit outcomes as $+1,-1$ and let $x,z$ be the two means. Write $a^2$ for the variance of $\mathbb E[X\mid R]$ and $b^2$ for the variance of $\mathbb E[Z\mid Q]$. Use only occupied qutrit columns. [Theorem 1.1 of the mixed moments paper](paper/moments.pdf) gives in bits

```math
I(A:B)-I(X:R)-I(Z:Q)\ge\frac{z^2a^2+x^2b^2}{4000\ln 2}
\qquad (|x|,|z|\le1/5).
```

If $xz\ne 0$ here, only products have zero gap. At $x=z=1/5$ the [rank-three example](checks/moments/example.py) has a gap strictly between $0.3204131616$ and $0.3204131617$ bits. The same two qubit probabilities admit a violation when the second system has dimension four.

## A stronger coefficient on the smaller square

Suppose each qubit setting gives the outcome $+1$ with probability between $45\%$ and $55\%$, including the endpoints. The sign holds for **every** compatible state. There is no cutoff on the conditional means. This removes the extra restrictions in the first row of the table below.

With $x,z$ the qubit means and $a^2,b^2$ the variances of the conditional means of $X$ given $R$ and $Z$ given $Q$, respectively, [Theorem 1.1](paper/central.pdf) gives in bits

```math
I(A:B)-I(X:R)-I(Z:Q)\ge\frac{z^2a^2+x^2b^2}{2000\ln 2}.
```

For example, in Section 7 both qubit means are $1/10$. Within each table the three conditional means are $9/14,-6/11,0$. The [interval check](checks/central/examples.py) evaluates the positive gap at rank four and again after mixing with the maximally mixed state. It removes the two zero eigenvalues exactly in the first case.

## When the two absolute means have large sum

Code the qubit outcomes as $+1,-1$. Let $x$ and $z$ be their means, each computed in its own table. If $|x|+|z|\ge 6/5$, [Theorem 1.1 of the fifth paper](paper/biases.pdf) gives

```math
I(Z:Q)+I(X:R)\le \frac{39999}{40000} I(A:B).
```

This holds at every rank, without any bound on the change in the qubit means upon conditioning on the qutrit. In this region the measured sum can equal the quantum mutual information only for products.

For $x=z=3/5$, Section 5 gives a full-rank example where each setting has three distinct conditional means and both Jensen differences in the crossed estimates are negative. The measurement losses make the gap positive. The same qubit means allow a strict violation with a **four-dimensional** second party.

## Three tests using only the paired tables

In either setting code the two qubit outcomes as $+1,-1$. Let $m$ be their mean and let $d$ be the largest absolute difference between the mean in an occupied qutrit column and $m$. Compute $(m,d)$ separately for each table. Each of these rows gives a sufficient condition for the zero bound.

| Apply the same row to **both** tables | Result in [the fourth paper](paper/signals.pdf) |
| --- | --- |
| $-1/10\le m\le 1/10$ and $d\le1/10$ | Corollary 1.2 |
| $d\le10^{-6}(1-m^2)$ | Theorem 6.1 |
| $d\le10^{-14}$ | Theorem 6.1 |

These tests allow any unmeasured qubit coordinate, arbitrarily rare outcomes and all ranks. They concern exact probability laws. A failed test is inconclusive. As another sufficient condition, Proposition 7.1 covers either measured mean within $10^{-8}$ of a pole. For the first row, if the unmeasured coordinate also has magnitude at most $1/10$, Theorem 1.1 gives an explicit positive gap whenever both measured informations are positive.

Theorem 2.1 in that paper strengthens a centered Jordan product bound by retaining the two orders of multiplication. The coefficient $1/9$ is optimal for that algebraic inequality. Its proof uses three rational matrices of rank 63. The test cutoffs above are sufficient and need not be optimal.

## What a single qutrit label can reveal

In the second paper let $J$ label an ensemble of qutrit states and let $\chi$ be its Holevo information. For every pair of nonnegative weights,

```math
a I(J:Q)+b I(J:R)
\le \frac{a+b+\sqrt{(a-b)^2+4ab/3}}2\,\chi .
```

The factor is optimal for every choice of weights. At $a=b=1$ it is $1+1/\sqrt3$. The same factor is sharp for relative entropy and its infinitesimal metric. Orthogonal signals with unequal priors approaching a point mass give sharpness in the limit. These two measurements concern **one label**. The original question uses two different qubit settings.

Section 5 of the second paper gives a relative bound on any excess. Write $c_*$ for the qubit coefficient defined there, about $0.790676$. Then

```math
I(Z:Q)+I(X:R)-I(A:B)
\le \frac{1-c_*}{1+2c_*}\min\{I(Z:Q),I(X:R)\}.
```

Section 6 also gives a test using only the two matched tables and the qubit state. Let $x,y,z$ be the three qubit Pauli means and $r$ their Euclidean norm. Put $a=\mathbb{E}[\mathbb{E}(X\mid R)^2]$ and $b=\mathbb{E}[\mathbb{E}(Z\mid Q)^2]$, omitting empty columns. If $y=0$ and $81x^2z^2\le 2ab(1-r^2)$, the proposed zero bound holds.

## Two distance bounds and a test using variances

The third paper proves that the factor in the weighted information bound is also optimal for squared Hellinger distance and for squared angular distance between square roots. For relative entropy it gives an additional correction for noncommuting states. In the full-rank example in Section 6 the correction certifies a positive gap even though the bound without it is negative. Both matched tables in that example have three distinct conditional means.

Here is another sufficient condition. Let $U$ and $V$ be the diagonal operators of the conditional means of **the same qubit observable** $X$ in the $R$ and $Q$ bases, respectively, minus the mean of $X$. Write $\tau=\rho_B$, $r_0=\operatorname{Tr}\tau U^2$ and $q_0=\operatorname{Tr}\tau V^2$. Use zero on empty outcomes. For $W=U,V$ put $\mathcal I(W)=\tfrac12\lVert[\sqrt\tau,W]\rVert_2^2$ with the Hilbert–Schmidt norm. If

```math
r_0\le2q_0,\qquad \mathcal I(U)\le r_0/200,\qquad \mathcal I(V)\le q_0/200,
```

then $I(A:B)-I(Z:Q)-I(X:R)\ge q_0/(250\ln 2)$ bits, including singular states. One may also exchange the settings.

## Cases with a proof of the zero bound in the first paper

Each row gives a sufficient condition. No condition in this table imposes a positive lower bound on the eigenvalues.

| Condition | Where to look |
| --- | --- |
| The qubit marginal lies in the region given by the secant inequality. This includes a uniform qubit readout. | Sections 1–4 |
| The joint state splits along one measured qutrit ray. Every zero-probability qutrit outcome gives such a split. | Section 6 |
| Subtracting the product of the marginals leaves a single tensor product or zero. This covers every mixture of two product states, including nonorthogonal records and unequal priors. | Section 8 |
| The qutrit marginal is uniform on its support. | Sections 10, 11 and 17 |
| The state is sufficiently close to the product set or the qubit marginal is sufficiently close to pure. | Sections 13–17 |
| One diagonal matrix of conditional qubit means commutes with the qutrit marginal. In particular, it suffices for one measured readout to attain its Holevo information. | Section 20 |
| Each table has at most two distinct conditional qubit means among occupied qutrit outcomes. | Sections 22–23 |
| One qutrit readout is uniform, or one qutrit outcome in either basis has probability at least $7/10$. | Section 24 |

The results use the actual Born tables. For example, the conditional mean at an occupied column in the first table is $\Pr(Z=+1\mid Q=j)-\Pr(Z=-1\mid Q=j)$. A uniform qutrit readout fixes the three column totals at $1/3$. The qutrit marginal may have coherences and zero eigenvalues.

## Other results

- With one qubit marginal fixed, the paper determines the largest excess over **all** finite-dimensional extensions and arbitrary finite measurements on the other side. A binary ensemble recorded in dimension four attains it. Maximizing also over the qubit gives an excess strictly between $0.0233623406931$ and $0.0233623406932$ bits.
- With one rank-one yes/no question in each setting on the other party, squared overlap $1/3$ suffices in every finite dimension. This is the theorem used after grouping columns with equal posteriors.
- For every $c<2\log(2)/27$ with the natural logarithm in the constant, there is a neighborhood of all products on which the gap in bits is at least $c\,I(Z:Q)I(X:R)$, also in bits. Section 14 gives the limiting example. Section 16 allows the rank and outcome supports to vary.
- Section 21 gives an information loss estimate for measurements and a sufficient matrix test using the two observed tables and the qubit marginal. The tables alone do not specify the unmeasured Bloch coordinate. A negative lower bound from that test would be inconclusive.

## Earlier restrictions on a hypothetical violation

These were necessary conditions in the earlier papers. The [unrestricted proof](paper/cover.pdf) rules out a violation directly and requires no stationarity hypothesis.

If a positive excess exists, some state attains its positive maximum. Sections 18 and 22 show that **every such maximizer** must have rank six, all twelve table entries positive and the stated logarithmic stationarity equation. This conclusion concerns maximizers. It does not independently rule out a smaller violation at a singular state.

A violation would require all four local readouts to be nonuniform. For the qutrit eigenvalues $s\ge t\ge u$, $t<2^{1000}u$ would be necessary, every qutrit outcome would have probability strictly between $t/10^6$ and $7/10$, and either $3s<7t$ or $t<10^6u$ would hold. Both measurements on the qutrit would lose information, neither score would commute with its marginal and at least one table would need three distinct conditional means. The two absolute qubit means would have to sum to less than $6/5$, with the larger strictly between $1/4$ and $0.9995$. The pair would have to be outside the [middle band in the odd trial paper](paper/odd.pdf). The three small-signal tests above must all fail. The [weighted bounds](paper/hidden.pdf) also require $C<29M/40$ and $Y_0<2M/25$ for a violation. All the [one-basis bounds](paper/square.pdf) must be negative in both orientations. The qubit marginal must be outside the band of [Theorem 1.1 of the fourth-power paper](paper/rotation.pdf). For every splitting of the qutrit into a plane and a line, both [bounds with coherence](paper/flag.pdf) must be negative. The qutrit entropy must lie strictly below the [bound from the joint spectrum](paper/tail.pdf). [Methods and limitations](ROUTES.md) gives more detail.

A violation must also fail every row in [Table 1 of the purification paper](paper/lift.pdf) and have a strictly negative lower estimate in (2). These tests alone cannot distinguish the sign everywhere. For example, a product with mixed marginals can have $d=e>0$, giving a negative estimate and zero actual gap.

## Contributions and review

Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex developed the arguments, carried out the computations and partial Lean formalization, generated and checked the rational certificates and drafted the papers. The articles and [prior-work review](PRIOR.md) credit the earlier authors and identify the results used.

For [Complementary quantum correlations on a qubit and a qutrit](paper/cover.pdf), separate Codex reviews examined the analytic estimates, the passage to the finite tests, complex matrix identities, interval arithmetic, coverage, the quantitative bound and equality. The [verification guide](checks/cover/README.md) records independent checks and their limits. The related work on joint spectra and purification was developed in parallel and is credited separately below.

For the [odd trial paper](paper/odd.pdf), three independent Codex reviews checked the square, the middle band and the large-mean proof. The reviews supplied separate coefficient and Bernstein calculations, direct complex evaluations, and a check of the singular limit. The release fixes the target of the band comparison in the verifier, requires both large-mean endpoints, and specifies the real part of each paired trace. [Verification details](checks/odd/README.md) distinguish the finite proofs from sample tests. The [Lean files](lean/Odd.md) formalize parts of the argument.

For the first paper, independent Codex sessions checked the supporting planes, quantitative bounds, obstruction, plane analysis, two-product and two-event arguments, local stability, measurement remainder, trace and binary reductions, and uniform and biased qutrit readouts. Those checks contributed the equality argument for three outcomes, the tangent certificate method, the rotated sign estimate, the sharp weight calculation and the trine reduction for a missing outcome.

The Jordan product question with skew information and an initial polynomial formulation arose during parallel work on the first paper. The second paper gives new reductions of the polynomial spaces. Independent Codex sessions checked the analytic arguments and the finite identities. The verification included a separate expansion using direct Weyl matrices, a second elimination order and tests on singular inputs.

The third paper builds on the Weyl coordinate and polynomial methods in the earlier work. A separate Codex session reviewed the analytic implications and the example. A second exact calculation verified the 14 matrices and both polynomial identities using coordinate actions and characteristic polynomials.

For the fourth paper, separate Codex sessions reconstructed the sharp polynomial with explicit Weyl matrices and two other reductions of the centering equations, checked positivity via characteristic polynomials, and reproduced the series through degree thirteen with explicit Pauli matrices. A further independent review covered the arbitrary-bias and measured-pole arguments. These reviews supplied the pure-state check of the two product orders, the orthogonal family covering ranks one through six and exact example checks.

For the fifth paper, separate Codex sessions checked the analytic reduction and the supporting planes. One contributed the independent integer verification by second-derivative interpolation and the test with a shorter radial series. The other checked the covariance sign, normalization, singular supports and dimension-four comparison, including tests at all six ranks. The proof uses the angular estimate from the third paper and the threshold estimate from the first. A further independent Codex review of the revised fifth paper contributed a second exact verification of the uniform bound, three sign and orientation checks, a separate calculation of the obstruction and the spectral argument excluding a common state.

For the paper near two fair qubit readouts, one independent Codex session reconstructed the binary loss and both measurement orders, tested extreme conditional means and identified a derivative check that was strengthened in the final verifier. Another contributed the [independent matrix expansion and characteristic polynomial check](checks/central/direct.py). The certificate calculation uses explicit rational matrix data. A [Lean proof](lean/CQC/CentralMatrix.lean) covers the Jordan estimate for arbitrary finite complex matrices under the stated Hermitian hypotheses.

The mixed moments paper starts from the binary information loss and Jordan product estimate in the paper on two nearly fair readouts. The new proof retains a mixed third moment, translates the matrix test and uses separate coefficients for the two orders. One independent Codex session checked the scalar estimates, entropy reduction, singular limits and examples. A second contributed the [explicit matrix verification](checks/moments/operator_verify.py) with alternate centering pivots, an independent integer congruence for positivity and [negative controls](checks/moments/operator_controls.py).

For the qutrit marginal paper, two independent Codex sessions reviewed the entropy and qutrit arguments. Both identified the same correction to the two lowest coefficients in the curvature proof. The analytic review checked both regularizations and prompted the sign-independent formulation of Lemma 5.1. The matrix review verified the polynomial identities independently and checked the example ranks, measurement laws and paired covariances over $\mathbb Q(\omega)$. The [rational checks](checks/marginal/README.md) and [Lean modules](lean/Marginal.md) describe which steps were verified and how.

For the one-readout paper, two fresh Codex sessions independently reviewed the proof. One checked the entropy losses, imaginary coordinate, Jordan estimate and singular limit. A separate calculation by that reviewer used principal minors, root isolation and a logarithm series to bound the gaps in the three examples. The other reviewer reconstructed the two variance comparisons and perturbations, checked both strict margins and tested the formulas on singular states and nearly unused outcomes. The earlier integer certificates for the Jordan moment, uniform metric and large outcome were replayed separately.

The weighted information paper combines a new criterion for Pauli weights with the earlier sharp qutrit inequality. It proves the comparison of two gains at arbitrary qubit means, including the optimal constant. One independent Codex review checked the Hessian reduction, the entropy argument and its support conditions, and contributed the [finite difference check](checks/hidden/interpolate.py). A separate Codex review checked the comparison of gains and contributed an [independent determinant test](checks/hidden/detcheck.py). The [Lean proofs](lean/Hidden.md) use a third calculation with polynomial enclosures.

For the spectral paper, one independent Codex session checked the metric argument and the limiting cases. It identified a correction to the proof for singular states. The final regularization preserves the qubit marginal. A second session verified the determinants and recovered all 38,304 positive coefficients by rational interpolation. It checked all eight information intervals independently by matrix inertia and a second logarithm series. The [Lean calculation](lean/Separation.md) derives the polynomial sign using integer arithmetic and proves the three-dimensional comparison under the stated angle condition.

For *Complex squares and information loss in two qutrit bases*, independent Codex reviews reconstructed the rational matrices and checked their ranks, the equality cases, the measurement loss and the limiting family. One review found that exchanging the settings already settled the first draft’s examples at equal weights. The revised states demonstrate the gain from unequal weights in both orientations. The [independent matrix check](checks/square/independent.py), [state calculations](checks/square/states.py) and [limiting checks](checks/square/limits.py) are adapted from that review. The finite positive semidefinite certificates are verified outside Lean.

For *Complementary correlations on every qutrit plane*, four independent Codex reviews checked the plane reduction, the extension to a third eigenvalue, the interval algorithms and the mixed examples. The final archive was replayed on all nine closed ranges. The [Lean development](lean/Twin.md) includes the elimination, interval implications and scalar steps. The complete finite calculations and the reduction from quantum states are outside Lean.

For the fourth-power paper, three independent Codex reviews checked the trace calculation, the uniform angular comparison and the polynomial identities, respectively. The first review contributed a half-angle simplification. Keeping both parts of the amplitude in the same estimate gives the factor $10^{-5}$ in nats on the two smaller squares. The second checked the strip and the rounding argument, recomputed the quadrature data and tested a subset of cells under an undefined-behavior sanitizer. The initial release checked all 960 cells of those squares. The third contributed the [independent polynomial expansion](checks/rotation/gram_direct.py) and [direct state tests](checks/rotation/mixed_direct.py). These programs verify all three polynomial identities and the four characteristic polynomials separately. For the extension to the band, a fourth independent Codex review reconstructed 414 coefficients, detected all 19 deliberately reversed mixtures and checked the interpolation and endpoint arguments. The revised release checks all 5,520 angular cells with integer arithmetic. The Lean modules prove [selected analytic and algebraic steps](lean/Rotation.md).

For *Mutual information under binary mixing and complementary measurements on a qutrit*, three independent Codex reviews checked the mixing bound, the sharpness example, the orientation calculation, the limiting argument and the coherent states. One review supplied the separate rational enclosure in [endpoint.py](checks/flag/endpoint.py). The [Lean development](lean/Flag.md) checks all 144 integer comparisons and the rational sum in the orientation argument. The operator and measure arguments remain manuscript proofs.

For *A joint spectral bound for complementary correlations on a qubit and a qutrit*, three independent Codex reviews examined the reductions and symmetry counts, arithmetic, singular cases, stated examples and first variation. The [exact calculation](checks/tail/README.md) tests 358,103 Hermitian matrices and includes a second method using principal minors. The [Lean development](lean/Tail.md) proves the grouped trace and entropy bounds and the implications of the spectral inputs. The physical construction of those inputs and the optimum expansion remain outside Lean.

The independent leading-minor calculation for the joint spectral paper was also run on all 358,103 matrices. It checked every row count against the first calculation. The [reproduction instructions](checks/tail/README.md) include the full second run.

For *Complementary correlations near a pure marginal*, five fresh Codex reviews covered the binary and orientation estimates, operator inequality, spectral projection, entropy cancellation and sharpness. The first reviews corrected a coefficient and supplied the joint projection argument that makes the entropy error independent of Bob’s dimension. Two subsequent reviews identified the need to separate the leading logarithm before estimating the remainder. The [proof in Section 7](paper/lift.pdf) and [Lean comparison](lean/CQC/LiftRate.lean) keep that coefficient. The [Lean report](lean/Lift.md) explains the scope of the four modules. The exact calculations and independent projector checks are bundled with the paper.

All reviews described here were internal. The papers have not been externally peer reviewed.
