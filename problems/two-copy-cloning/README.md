# Two copies of the quantum cloning game

**The exact value is open.** The referee sends both bits to both players. Each player may process the two positions jointly. The initial state, the referee's marginal and the finite local dimensions are arbitrary.

| What is known | Winning probability |
| --- | --- |
| Achieved by a three-cycle strategy | $0.57481515620563046788\ldots$ |
| Strict upper bound, including the commuting model | $0.57488965882107157466$ |
| Width of the remaining interval | Less than $0.000074502616$ |

[Current bound](paper/orbits.pdf) · [LaTeX](paper/orbits.tex) · [Source bundle](paper/arxiv/orbits.tar.gz) · [Exact checks](certificate/orbits/README.md) · [Lean coverage](lean/README.md) · [Remaining obstacle](ROUTES.md)

**[What does a small rotation cost?](paper/fourth.pdf)** Optimize the input and Alice’s channels while varying Bob’s two mixed responses near the three-cycle construction. The [calculator](checks/fourth/README.md) takes five matrices and bounds the coefficient of the fourth power of the step. A label that never appears in the starting strategy can still change this coefficient.

```sh
python3 -IB checks/fourth --example unused
```

**[Which decoder works best as the questions change?](checks/reflections/README.md)** For a common Hermitian control and equal probabilities within each pair of questions, the optimal direction changes twice. The program encloses the best score in that family and can produce a strategy.

**[Change the question probabilities](checks/decoders/README.md).** The two mixed questions ask each player for one qubit. Should each player send the same decoded qubit to either wire or change the decoder? Compare the reuse and cycle strategies at any weights in the order **00, 01, 10, 11**. For example, reuse wins this comparison at weights $3,9,7,5$.

```sh
python3 -IB checks/decoders weights 3 9 7 5 --json |
  python3 -IB checks/decoders verify -
```

**[Test your own channels](checks/strategy/README.md).** The checker finds the best input state for fixed responses, compares its score with the cubic benchmark or a decimal, and produces a witness. A second calculation verifies the characteristic polynomial and plays the state through the channels. It accepts unequal input dimensions, complex Kraus matrices in the documented exact format and joint processing of the two outputs.

```sh
python3 -IB checks/strategy solve checks/strategy/cubic.json --json |
  python3 -IB checks/strategy verify checks/strategy/cubic.json -
```

**[Can the channels meet the angle condition?](checks/dilation/README.md)** This is a different question from optimizing the state. The test asks whether *some* choice of private systems and unitary implementations puts the channels in a class where the cubic bound holds. For each mixed question either player may supply the required angle bound. A negative answer excludes this proof for that choice of players. It says nothing about whether the channels beat the benchmark.

```sh
python3 -IB checks/dilation pair checks/strategy/cubic.json
python3 -IB checks/dilation verify checks/dilation/plane.json checks/dilation/plane-bounds.json --player alice --wires 1
```

**[Test every choice of output rows for fixed amplitudes.](checks/transfers/README.md)** Supply two symmetric matrices and an orthogonal matrix from the [two-matrix formulation](paper/twolabels.pdf#page=5). In the example below the quick test is inconclusive. The second command proves that every row orientation passes, including after adding unused dimensions.

```sh
python3 -IB checks/transfers test checks/transfers/oblique.json
python3 -IB checks/transfers verify checks/transfers/oblique.json checks/transfers/oblique-check.json
```

**How to read the [earlier illustrated proof](paper/retained.pdf).** Figure 1 shows the two Bell pairs tested for each question. Figure 2 enlarges the remaining interval. Figure 3 shows the share of long words in each class of error terms. Figure 4 explains why four rational inequalities cover every possible value in the range being excluded. The three-cycle strategy could already be optimal.

Let $\tau$ be the largest real root of $t^3-14t^2+47t-26$. The commuting value is $\omega_{\rm c}$. As of 1 January 2027,

```math
\frac{\tau}{16}\le\omega_2\le\omega_{\rm c}< U=0.57488965882107157466.
```

[Liuning Peng](https://gist.github.com/Magicalliuning/8ddec46735b6663f0c617a4e298cca38/b6681c494f52cb47ac0bd0fc6f897e7fecd3debf) credits skippyssk with the three-cycle construction. [Xiang](https://doi.org/10.5281/zenodo.25004547) and [Patel](https://github.com/ronak14p/two-copy-quantum-cloning-bound/tree/36b65a8decb1df7f700eb9398b5e58298096cb21) obtained the cubic score. The [certificate](certificate/orbits/README.md) adds 90 squares to the earlier signed comparison. Two expansions verify the [tables and strict inequalities](checks/interval-orbits.json). See [prior results and credit](PRIOR.md).

**When is the best score known?** Take the part of the shared state that passes question 01. Apply the responses for 10 to that part. Do the tested outputs agree with the referee about whether the two bits are equal or different? Repeat with 01 and 10 exchanged. This mathematical check on a strategy adds no round to the game.

If both parity predictions are perfect, the maximum score is exactly $\tau/16$. The proof allows incompatible measurements on the same player. A separate result applies when each player's four original computational bit projections commute.

A different check also gives the exact score. Take the part that passes 01 and recheck its two Bell pairs with Alice's response for 00 and Bob's for 11. Repeat on the part that passes 10. If **Alice never passes alone** in either recheck, the maximum is $\tau/16$. The same holds with the players exchanged. [Figure 1](paper/oneway.pdf) shows the four possible outcomes.

| Hypothesis | Conclusion |
| --- | --- |
| All finite strategies | $\tau/16\le\omega_2<0.57488965882107157466$ |
| Alice never passes alone in the two Bell rechecks | The maximum is $\tau/16$ |
| Either [crossed invariance or the angle condition](paper/cosines.pdf#page=2) in the four-projection model | The maximum is $\tau/16$ |
| [Two prescribed labels at 01](paper/pairs.pdf#page=2), either stated rule for mixing the other two and arbitrary responses at 10 | The maximum is $\tau/16$ |
| The [three prescribed labels at 01](paper/completion.pdf#page=2) with arbitrary unitary completion and unrestricted responses at 10 | The maximum is $\tau/16$ |
| Perfect parity predictions in both directions | The maximum is $\tau/16$ |
| The four original bits commute on each player | $\tau/16\le\omega_{\rm bit}\le0.57482785434$ |
| The same commutations and the angle condition below | The maximum is $\tau/16$ |

Under the commutation hypothesis, any gates beating the cubic score would have a maximizing state with a **positive parity error below 0.91%**, conditional on passing a uniformly sampled mixed question. The [proof](paper/parity.pdf#page=8) uses separate bounds for the two types of questions.

For 01 and 10, choose one player each time. On that player compare the endpoint bit on the other wire before and after the mixed response's bit flip. The angle condition allows squared principal cosines at most $9/16$ or exactly $1$ for the two chosen pairs. The other two pairs are unrestricted. The [paper](paper/readouts.pdf#page=2) gives the definition and a rotation example. The commutations here concern bits on the **same** player. They are different from the commutation **between** players in the definition of $\omega_{\rm c}$.

[Zhang and Cui](PRIOR.md#compatible-readouts-and-the-search-of-24-december-2026) prove the cubic value under compatibility conditions on the tested bits and their conjugates by the mixed flips. This includes the block permutations studied below. The [bit-flip result](paper/angles.pdf) keeps commutation of the original computational bits and allows two weaker alternatives for their conjugates. In both classes we determine the optimal pure states and prove stability estimates independent of dimension.

[Lean 4](lean/README.md) proves that finite local channels attain the cubic score and that the unrestricted supremum is strictly below $0.577956458392242$. This improves on the original $(11+\sqrt{65})/32$ without a numerical certificate. The [channel model](lean/Cloning/Channels.lean), reversible model and [public statement](checks/compare_statement.py) have the same sets of scores. The variational proof is a written argument. Lean checks the [finite estimate on the branch norms](lean/Cloning/BranchMass.lean) and the [earlier numerical implication](lean/Cloning/Variational.lean). The [residual proofs](lean/Cloning/ResidualPrice.lean) include directed overlap, a stronger bound on the mass and an earlier arithmetic comparison. [Diagonal subtraction](lean/Cloning/Diagonal.lean) checks general facts about the six matrices. [Signed correction](lean/Cloning/Extended.lean) proves the finite mass bound, selected inequalities and both numerical implications under explicit hypotheses. [Shifted squares](lean/Cloning/Projection.lean) covers the translations, the eigenvector identity, two limit tests for variations under stated remainder hypotheses and the numerical estimates. [Pauli words](lean/Cloning/BellWords.lean) checks the two-projection inverse and scalar certificate margins. [The signed estimate](lean/Cloning/ReturnSlope.lean) checks the earlier bound under explicit moment and coefficient hypotheses. [Growth](lean/Cloning/Growth.lean) checks the improved mass estimate, the scalar comparisons and the finite iteration under the stated growth hypothesis. [Accepted inputs](lean/Cloning/Increments.lean) checks the change to each variation, retention of a square, and the combined upper estimate under the two signed expansions and explicit inequalities. The physical paths, the limiting identity for the game and the large integer expansions are outside Lean.

The [spectral approximation](paper/levels.pdf#page=6) gives $p_k\le\omega_2\le p_k+2/(k+2)$. It restricts the positive Schmidt coefficients of the two free mixed branches to $k$ prescribed magnitudes up to one common factor. The ranks remain unbounded. This convergence concerns separate players. The [Pauli word bounds](paper/bellwords.pdf) converge to the commuting value, which could be larger.

## Papers and results

- **[A multiplier test for upper bounds on two-copy quantum cloning](paper/orbits.pdf)** gives the strict upper bound above and determines the range of multipliers that work for a proposed set of squares and equations. [LaTeX](paper/orbits.tex) · [Source archive](paper/arxiv/orbits.tar.gz) · [Reproduction](certificate/orbits/README.md)

- **[The fourth-order response of the two-copy quantum cloning game](paper/fourth.pdf)** computes the optimized leading loss near the cycle and proves that coupling independent summands with quadratic corrections cannot improve on the best summand. [LaTeX](paper/fourth.tex) · [Source archive](paper/arxiv/fourth.tar.gz) · [Calculator and checks](checks/fourth/README.md)

- **[Changes of optimal decoder in weighted two-copy quantum cloning](paper/reflections.pdf)** determines the value when each player reuses a decoder and identifies two transitions in a family of Hermitian controls. [LaTeX](paper/reflections.tex) · [Source archive](paper/arxiv/reflections.tar.gz) · [Calculator and checks](checks/reflections/README.md)

- **[A tighter upper bound for two-copy quantum cloning](paper/retained.pdf)** recovers part of thirteen sums of squares discarded in an earlier comparison. Keeping the coefficient signs until the last step gives a strict bound for every finite strategy and for the commuting model. [LaTeX](paper/retained.tex) · [Source archive](paper/arxiv/retained.tar.gz) · [Reproduction](certificate/short/README.md) · [Interval](checks/interval-short.json) · [Lean scope](lean/README.md#combining-signed-words-of-length-at-most-four)

- **[Optimal states and responses for a two-copy quantum cloning strategy](paper/decoders.pdf)** determines the best state for the three-cycle responses at any distribution and the whole top eigenspace for positive weights. The second distinct eigenvalue at uniform weights is $9/16$. Holding the corresponding optimal state fixed, both players together cannot improve any of the four questions, even using a no-signalling channel. For other weights the two separate optima can coexist with a strictly better joint strategy. [LaTeX](paper/decoders.tex) · [Source archive](paper/arxiv/decoders.tar.gz) · [Calculator and tests](checks/decoders/README.md) · [Lean scope](lean/README.md#the-cycle-and-the-fixed-state-comparison)

- **[A trace inequality for two-copy quantum cloning](paper/transfers.pdf)** proves the cubic upper bound for accepted vectors when opposite-label amplitudes commute and matching amplitudes have commuting squares. The signs may still fail to commute. For general data the comparison can lose at most 46 times the relative distance to a simultaneous diagonal fit, per unit of mass. At a fixed leakage cost, bounding the positive matrix by the identity drops the best projection coefficient from about $0.9673$ to $0.7824$. Both equality examples fit on a plane. See the [LaTeX](paper/transfers.tex), [one-file source archive](paper/arxiv/transfers.tar.gz), [test cases](checks/transfers/README.md) and [formal coverage](lean/README.md#trace-comparisons).

- **[Which channels admit compatible readouts in two-copy quantum cloning?](paper/realizations.pdf)** gives a necessary and sufficient test on the channels themselves. It keeps each player's full two-qubit endpoint channel and the tested qubit of each mixed channel. For an input of dimension $n$, three overlapping positive matrices of order $3n$ suffice for each chosen angle constraint. A common realization of total dimension $16n$ always suffices when feasible, and some inputs require it. The paper also finds the exact tradeoff between changes to the endpoint and mixed channels. [LaTeX](paper/realizations.tex) · [Source archive](paper/arxiv/realizations.tar.gz) · [Test and verify](checks/dilation/README.md) · [Lean scope](lean/README.md#recognizing-compatible-channels)

- **[Address measurements in two-copy quantum cloning](paper/cosines.pdf)** gives two cases with maximum $\tau/16$ in Peng's four-projection formulation. The [first](paper/cosines.pdf#page=2) requires the matching address to preserve each label space on Alice at one mixed test and Bob at the other. The [second](paper/cosines.pdf#page=3) allows noncommuting projections on all four measurements. After removing the common directions, the squared norm of the address projection on each remaining label space is at most $1/4$. [Equation (39)](paper/cosines.pdf#page=15) isolates five terms that can lose their sign in the unrestricted game. [LaTeX](paper/cosines.tex) · [Source with coefficient data](paper/arxiv/cosines.tar.gz) · [Exact checks](checks/cosines/README.md) · [Lean scope](lean/README.md#address-measurements-and-the-quarter-bound)

- **[One-sided Bell rechecks in two-copy quantum cloning](paper/oneway.pdf)** proves the cubic maximum under a one-way implication between the two recheck outcomes. The estimate for small errors is independent of dimension. [LaTeX](paper/oneway.tex) · [Source archive](paper/arxiv/oneway.tar.gz) · [Exact checks](checks/oneway.py) · [Matrix examples](checks/oneway_numeric.py) · [Lean scope](lean/README.md#one-sided-bell-rechecks)

- **[Mixing two labels in the two-copy quantum cloning game](paper/pairs.pdf)** prescribes four positions on each side at 01. On the last two labels the players can each use a joint unitary, with the probability of changing rows bounded by $1/4$ for every input in one row. A separate rule lets one pair mix arbitrarily and bounds the other. [Figure 1](paper/pairs.pdf#page=2) shows both rules. Both responses at 10 are unrestricted. The maximum is $\tau/16$ in each family. [LaTeX](paper/pairs.tex) · [Source archive](paper/arxiv/pairs.tar.gz) · [Exact checks](checks/pairs/README.md) · [Lean scope](lean/README.md#mixing-two-labels-at-question-01)

- **[Unitary completions at one question in two-copy quantum cloning](paper/completion.pdf)** allows both players to respond arbitrarily at 10. At 01 it removes the previous restriction on how often the fourth label can switch positions. [Figure 1](paper/completion.pdf#page=2) gives the six positions still prescribed. [Figure 2](paper/completion.pdf#page=3) shows the two optimal patterns. Section 7 classifies the accepted mixed answers, including their phases and Schmidt coefficients. [LaTeX](paper/completion.tex) · [Source archive](paper/arxiv/completion.tar.gz) · [Two exact checks](checks/completion/README.md) · [Lean scope](lean/README.md#arbitrary-fourth-label-completions)
- **[Two-copy quantum cloning with one unrestricted mixed response](paper/routing.pdf)** leaves both players free at 10. The three prescribed labels at 01 allow independent unitaries on a private space of any finite size. The fourth label can change position under either of the [two tests](paper/routing.pdf#page=3). The [comparison plot](paper/routing.pdf#page=5) shows how they differ. [LaTeX](paper/routing.tex) · [Source archive](paper/arxiv/routing.tar.gz) · [Two exact checks](checks/routing/README.md) · [Lean scope](lean/README.md#one-unrestricted-mixed-response)

- **[Parity agreement in two-copy quantum cloning](paper/parity.pdf)** proves the sharp value with perfect parity predictions. The example in Section 5 attains the bound at zero error even though neither player has a common binary readout in any fixed bases. [LaTeX](paper/parity.tex) · [Source archive](paper/arxiv/parity.tar.gz) · [Exact checks](checks/parity.py) · [Complex examples](checks/parity_numeric.py) · [Lean coverage](lean/README.md#parity-agreement)

- **[Two-copy quantum cloning with commuting computational readouts](paper/readouts.pdf)** bounds the possible gain above the cubic score by $0.000012699$ if the four original bits commute on each side. The key step applies two sets of projections in a fixed order so the bit flip can change the other readouts. The angle theorem covers the two value results in the earlier bit-flip paper. The stability conclusions there still require their original hypotheses. [LaTeX](paper/readouts.tex) · [Source archive](paper/arxiv/readouts.tar.gz) · [Exact tables](checks/readouts.py) · [Winning strategy](checks/readouts_game.py) · [Lean coverage](lean/README.md#ordered-measurements)

- **[A transition between two optimal strategies for weighted two-copy cloning](paper/supportweights.pdf)** determines the optimum for all positive paired weights under [Peng’s support condition](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note14-md). In his four-projection formulation, each label support must be invariant under its own readout. The single-label and three-cycle scores meet at $s=(1+\sqrt{41})/2$. The paper gives a sharp coefficient for the off-diagonal mass at every disagreement weight from zero to $d$ on the three-cycle branch. This does not narrow the unrestricted interval. [LaTeX](paper/supportweights.tex) · [Source archive](paper/arxiv/supportweights.tar.gz) · [Exact tests](checks/supportweights.py) · [Obstruction](checks/omit_difference.py) · [Lean scope](lean/README.md#invariant-supports-and-weights)

- **[Varying the accepted inputs in two-copy quantum cloning](paper/increments.pdf)** gives the preceding upper bound. Keep each local generator fixed and subtract the variation evaluated at a second accepted input. The terms with two generators cancel. Two programs check the remaining signed coefficients and recover the same rational upper bound. [LaTeX](paper/increments.tex) · [Source archive](paper/arxiv/increments.tar.gz) · [Reproduction](certificate/increments/README.md) · [Interval](checks/interval-increments.json) · [Lean scope](lean/README.md#varying-the-accepted-inputs)

- **[Rounding finite word data with small commutators and an application to two-copy quantum cloning](paper/rounding.pdf)** proves the earlier upper bound $U_{\rm r}=0.57488973830423836614\ldots$. A level-$N$ two-party moment table has a finite projective realization through length $2k$ with cross-party commutators of norm at most $\pi/[4(N-1-k)]$ for $1\le k\le N-2$. For the separate Pauli word tests below, $\alpha_m\le U_{\rm r}+1/(4k^2)$ for $m\ge 2^{340k+160}$. In particular $\alpha_{2^{16480}}<0.575$. The construction does not give separated players. [LaTeX](paper/rounding.tex) · [Source archive](paper/arxiv/rounding.tar.gz) · [Reproduction](certificate/README.md#rounding-and-growth) · [Exact comparisons](checks/commutators.py) · [Interval](checks/interval-commuting.json) · [Examples](checks/rounding.py) · [Lean scope](lean/README.md#rounding-and-growth)

- **[Bipartite tests and two-copy quantum cloning with few distinct Schmidt coefficients](paper/levels.pdf)** proves the approximation above. With one common positive magnitude the four-branch quotient is strictly below $0.57458457$. A relaxation using pairwise projection tests lies between $0.57458456$ and $0.57458457$ for this case. It exceeds $0.5756$ on every grid with $k\ge1157$, so it cannot certify the unrestricted value by itself. A general result for products of two contractions gives approximation error of order $1/k$, sharp for a family of tests even with local channels. [LaTeX](paper/levels.tex) · [Source archive](paper/arxiv/levels.tar.gz) · [Data](checks/levels) · [Integer check](checks/levels/spectra.py) · [Independent check](checks/levels/spectra_cross.mjs) · [Tests](checks/levels/test_spectra.py) · [Lean scope](lean/README.md#distinct-schmidt-coefficients)

- **[Pauli words at the two mixed questions in quantum cloning](paper/bellwords.pdf)** gives the earlier bound $\omega_{\rm c}<0.574889738306$ by retaining the sign in a trial comparison. It also gives a finite semidefinite test for every length of Pauli words in a bound with one player fixed and both endpoint tests eliminated. The best bound at length three lies strictly between $0.57631533$ and $0.57631548$. The bounds decrease to $\omega_{\rm c}$. We do not know if this limit agrees with $\omega_2$. [LaTeX](paper/bellwords.tex) · [Source archive](paper/arxiv/bellwords.tar.gz) · [Integer data](checks/bell3.json) · [First check](checks/bell3.py) · [Second check](checks/bell3_cross.mjs) · [Signed estimate](checks/signed_trial.py) · [Insertion test](checks/trial_moments.py) · [Interval](checks/interval-signed.json) · [Lean scope](lean/README.md#pauli-words-and-the-signed-estimate)

- **[Shifted Gram squares for two-copy quantum cloning](paper/projection.pdf)** proves the earlier strict bound $\omega_2<0.5748897384$. It translates three families of long words by shorter ones. A one-sided eigenvector equation evaluated at a trial score gives another cancellation with a controlled error. The two expansions agree on 640,017 signed coefficients. Both the derivative and finite-rotation calculations yield a strict comparison. [LaTeX](paper/projection.tex) · [Source archive](paper/arxiv/projection.tar.gz) · [Reproduction](certificate/expanded/README.md) · [Interval](checks/interval-projected.json) · [Lean scope](lean/README.md#shifted-gram-squares)

- **[A missing power sum and trace bounds for two-copy quantum cloning](paper/moments.pdf)** proves a limitation of the four-setting method. For every degree $m$ there are inputs of dimension $O(m^9)$ for which all separate traces through degree $m$ agree on the five prescribed matrices, while a one-sided estimate exceeds its target by more than $0.000095$. The scalar construction has sharp order $m^{2r+1}$ for a missing power of fixed order $r$. Neither result changes the unrestricted interval. [LaTeX](paper/moments.tex) · [Source archive](paper/arxiv/moments.tar.gz) · [Inputs](checks/moments.json) · [Integer check](checks/moments.py) · [Rational check](checks/moments_cross.py) · [Source comparison](checks/moments_source.py) · [Lean scope](lean/README.md#a-missing-power-sum-and-separate-trace-bounds)

- **[Bit flips and near-optimal states in two-copy quantum cloning](paper/angles.pdf)** proves the value $\tau/16$ in two classes. Both require the four original tested computational bits to commute on each side. Conjugate the endpoint bit on one wire by the mixed flip on the other. In the first class each pair of original and conjugated bits has squared principal cosines in $[0,1/8]\cup\{1\}$. In the second, for each mixed question at least one player's conjugate commutes with that player's two endpoint bits. Optimal pure states are coherent sums of blocks of dimension eight per player. The referee marginals form a segment. [LaTeX](paper/angles.tex) · [Source archive](paper/arxiv/angles.tar.gz) · [Angles](checks/angles.py) · [Designated players](checks/angles_designated.py) · [Second check](checks/angles_cross.py) · [Gates](checks/angles_game.py) · [Lean scope](lean/README.md#bit-flips-and-near-optimal-states)

- **[Commuting bit readouts without private qubits in two-copy quantum cloning](paper/qubit.pdf)** determines the optimum $0.571538751496186892\ldots$ for two qubits per player with unitary responses when the four tested computational bits commute on each side. Real gates attain it. All four mixed bits must be parity functions with matching offsets. If either player lacks a private register the upper bound is $0.57229930625$, regardless of the other private dimension, under the same commutation assumption. [LaTeX](paper/qubit.tex) · [Source archive](paper/arxiv/qubit.tar.gz) · [Exact checks](checks/qubit.py) · [Independent verifier](checks/qubit_cross.py) · [Gates](checks/qubit_witness.py) · [Lean scope](lean/README.md#computational-readouts-with-no-private-register)

- **[Product inputs for a four-setting test in two-copy quantum cloning](paper/product.pdf)** determines the exact threshold $0.57038075288506\ldots$ in game units when the matrix in the [four-setting test](paper/schmidt.pdf) has rank one. It characterizes equality and gives the same bound for any rank if nine compressed observables on one side commute. With all occupied label pairs compatible, the threshold is strictly above $0.5733955$ and at most $0.574$. The latter interval also holds for rank at most two if incompatible pairs vanish jointly at every pair of settings. [LaTeX](paper/product.tex) · [Source archive](paper/arxiv/product.tar.gz) · [Exact algebraic check](checks/array_rank_exact.py) · [Rank-two checks](checks/array_joint.py) · [Lean scope](lean/README.md#product-inputs-for-the-four-setting-test)

- **[Finite shifts and nonattainment for a restriction of two-copy quantum cloning](paper/shifts.pdf)** determines two restricted thresholds by increasing finite matrices on pairs of binary trees. The error is at most $7(1-\cos(\pi/(n+1)))/3$ at depth $n-1$ for $n\ge8$, in the parameter $s=16p-4$. Both require unbounded input Schmidt rank in the limit. For compatible labels with the full disagreement cost, the threshold in game units lies in $(0.57349,0.574]$. Nonattainment with that cost is proved under the additional equality of the two maps specified in the paper. [LaTeX](paper/shifts.tex) · [Source archive](paper/arxiv/shifts.tar.gz) · [Tree computation](checks/shifts_tree.cpp) · [Bell projections](checks/shifts_game.py) · [Lean scope](lean/README.md#finite-shifts-and-nonattainment)

- **[Correcting signed residuals in a bound for two-copy quantum cloning](paper/correction.pdf)** proves the preceding upper bound of $0.57489157165809890507\ldots$. It retains the signs of 445 large coefficients left by the variational identity. An additional sum of 54 squares cancels most of their contribution. Two expansions agree on all 512,564 signed coefficients before elimination. Differentiated rotations and finite rotations give separate bounds below $0.574891572$. [LaTeX](paper/correction.tex) · [Source archive](paper/arxiv/correction.tar.gz) · [Integer factors and instructions](certificate/extended/README.md) · [Primary calculation](certificate/extended/bound.py) · [Physical expansion](certificate/extended/direct.py) · [Finite rotations](certificate/extended/finite.py) · [Lean scope](lean/README.md#signed-residual-correction)

- **[Residual bounds for two-copy quantum cloning](paper/charges.pdf)** proves the earlier upper bound $0.57489928378$ using the same 254 families of words as the variational paper. A change of recipient gives a factor of one half per slot that changes in a common direction. This gives a factor of one quarter between 00 and 11 and a factor of one half between 01 and 10. A lower bound on the input variation reduces the error. Subtracting six signed diagonal matrices from the ordinary Gram matrices gives a further gain of about $3.88\times 10^{-7}$. [LaTeX](paper/charges.tex) · [Source archive](paper/arxiv/charges.tar.gz) · [Residual sums](checks/reprice.py) · [Diagonal check](checks/diagonal.py) · [Integer elimination](checks/diagonal.cpp) · [Reproduction](certificate/README.md#residual-bounds) · [Lean scope](lean/README.md#residual-bounds)

- **[Endpoint agreement and the referee state in two-copy quantum cloning](paper/trines.pdf)** determines the score under endpoint agreement for every positive symmetric weighting. At equality the normalized sum consists of rotated copies of the three-cycle strategy on orthogonal local spaces. The referee marginal then has an explicit set of possible correlation matrices. [LaTeX](paper/trines.tex) · [Source archive](paper/arxiv/trines.tar.gz) · [Polynomial check](checks/trine_game.py) · [Complex matrix tests](checks/trine_frames.py) · [Lean scope](lean/README.md#endpoint-agreement)

- **[A three-row inequality and weighted two-copy quantum cloning](paper/cyclic.pdf)** gives the exact score with a common binary readout on both players when $00,11$ each have probability $p$ and $01,10$ each have probability $1/2-p$. The interval starts at $p(39/100)=0.24793675\ldots$ and ends at $1/2$. The readout is a measurement that can recover the inserted bit in either mixed question on the occupied inputs. [Liuning Peng](https://gist.github.com/Magicalliuning/8ddec46735b6663f0c617a4e298cca38/b6681c494f52cb47ac0bd0fc6f897e7fecd3debf) already proved the uniform case with a readout on just one side. At uniform questions the new estimate uses both error masses, with coefficient $21\,000\,000$ on their sum. It gives no general sign when both errors are positive. [LaTeX](paper/cyclic.tex) · [Source archive](paper/arxiv/cyclic.tar.gz) · [Integer polynomials](checks/cyclic.json.gz) · [First check](checks/cyclic.py) · [Second check](checks/cyclic_cross.py) · [Perturbations](checks/test_cyclic.py) · [Physical scores](checks/cyclic_game.py) · [Lean steps](lean/Cloning/Cyclic.lean)

- **[Matching and compression in the two-copy quantum cloning game](paper/matching.pdf)** determines three sharp thresholds for the [equivalent four-setting test](paper/schmidt.pdf) when one player fixes the position part of the label. With the sign condition the threshold in probability units is $0.5741272645\ldots$. Without it the threshold is $0.5749677418\ldots$, strictly above the unrestricted upper bound. The paper proves Bell pair extraction in this class, necessary variation for both players in general and a sharp operator inequality under two compression hypotheses. [LaTeX](paper/matching.tex) · [Source archive](paper/arxiv/matching.tar.gz) · [One fixed position](checks/one_position.py) · [Independent table check](checks/one_position_cross.py) · [Lean steps](lean/Cloning/OnePosition.lean)
- **[Two labels and a matrix inequality for two-copy quantum cloning](paper/twolabels.pdf)** gives the exact uniform score $\tau/16$ in Peng’s four-projection formulation when each mixed projection uses at most two labels. For pairs with different directions it gives the strict upper bound $9191/16000$. Theorem 2.1 reformulates the unrestricted comparison and Theorem 4.1 bounds the loss of the estimate when extra labels occur. [LaTeX](paper/twolabels.tex) · [Source archive](paper/arxiv/twolabels.tar.gz) · [Integer witnesses](checks/transverse.json) · [Exact check](checks/transverse.py) · [Second check](checks/transverse_cross.py)
- **[Two assigned directions in the two-copy quantum cloning game](paper/directions.pdf)** proves the sharp three-cycle score when two address directions in one mixed test occur only at their respective labels on both players. All four labels are allowed, with no condition on the other mixed test. The proof includes an interval of weighted scores, a bound on the mass at the two extra labels and a classification of equality. [LaTeX](paper/directions.tex) · [Source archive](paper/arxiv/directions.tar.gz) · [Exact checks](checks/directions.py) · [Lean scope](lean/README.md#two-assigned-directions)

- **[Block-diagonal prices in two-copy quantum cloning](paper/pinching.pdf)** exhibits commuting binary measurements in dimension three for which every feasible matrix at the three-cycle score needs an entry larger than 0.0070682410. A sum of matrices block diagonal for the respective measurements forces this entry to vanish. For one rank-one record per list the paper computes sharp thresholds for allowing a positive correction. [LaTeX](paper/pinching.tex) · [Source archive](paper/arxiv/pinching.tar.gz) · [Rational checks](checks/pinching.py) · [Lean scope](lean/README.md#block-diagonal-prices)

- **[The cost of polynomial bounds for a spectral test in two-copy quantum cloning](paper/spectral.pdf)** determines how close polynomial majorants of Peng's signed spectral inverse can get to the sharp value in the two-label class. The optimal loss at degree $m$ has order $R^{-m}$, with $R+R^{-1}=16w_{*}-4$ and $R>1$. The lower bound holds even if one chooses a different polynomial for every instance. [LaTeX](paper/spectral.tex) · [Source archive](paper/arxiv/spectral.tar.gz) · [Exact checks](checks/spectral.py) · [Lean scope](lean/README.md#spectral-comparison)

- **[One-sided address restrictions in two-copy quantum cloning](paper/addresses.pdf)** gives an exact value of $0.5722251821\ldots$ if one player uses the four prescribed address projections on one mixed test. With two active labels in that test, either of two support conditions on just one player gives the exact three-cycle score. The paper also treats a case with two extra labels, describes the equality records and proves bounds for intervals of weights. The other mixed test is unrestricted. [LaTeX](paper/addresses.tex) · [Source archive](paper/arxiv/addresses.tar.gz) · [Integer data](checks/supports.json) and [overlap data](checks/overlap.json) · [Analytic checks](checks/address.py) · [First](checks/supports.py), [second](checks/supports_cross.py) and [third](checks/supports_factor.cjs) matrix checks · [Tests](checks/test_supports.py) · [Lean scope](lean/README.md#address-restrictions)

- **[Reading a mixed label in the two-copy quantum cloning game](paper/private.pdf)** considers the four-projection formulation. If a single player can recover the label of just one mixed test from the private register after acceptance, the score is below $0.5746$. At scores of at least $0.574815$, the wrong-guess mass for each player and each test is at least $31/130000$ of the total mixed mass. An example with a constant first label scores above $0.57380390462$. [LaTeX](paper/private.tex) · [Source archive](paper/arxiv/private.tar.gz) · [Data](checks/private.json) · [Determinants](checks/private.py) · [Second elimination](checks/private_cross.py) · [Example](checks/private_example.py) · [Regression tests](checks/test_private.py) · [Lean scope](lean/README.md#reading-a-mixed-label)

- **[Regularity of matrix bounds for two-copy quantum cloning](paper/regularity.pdf)** determines the best bound from a one-sided matrix comparison whose entries have a second-order Taylor expansion at zero in the record amplitudes. It equals the three-question relaxation value $0.5779564583\ldots$. Even with one label in each mixed projection the obstruction occurs in dimension four, while the actual optimum in that class is $(5+\sqrt{17})/16$. On normalized inputs a uniform improvement by a fixed amount requires polynomial degree at least of order $n^{1/3}$ in record dimension $n$. [LaTeX](paper/regularity.tex) · [Source archive](paper/arxiv/regularity.tar.gz) · [Exact checks](checks/regularity.py) · [Lean scope](lean/README.md#regularity-of-matrix-bounds)
- **[A uniform neighborhood for orthogonal records in two-copy quantum cloning](paper/neighborhood.pdf)** proves a sharp local bound in [Liuning Peng’s equivalent measurement problem](https://gist.github.com/Magicalliuning/6eb2648f9a98ad7685f20b8d3f5d8a23/436806d614ac7bf3075c7164477faf4c959852d1#file-note07-md). The cubic score is an upper bound within $10^{-6}$ of six reference projections on one side and is attained at the center. The opposite player and both auxiliary dimensions are unrestricted. [Section 5](paper/neighborhood.pdf#page=11) gives an exact semidefinite test for any fixed measurement pair and bounds the loss on both sides near the center. [LaTeX](paper/neighborhood.tex) · [Source archive](paper/arxiv/neighborhood.tar.gz) · [Integer check](checks/neighborhood.py) · [Independent calculation](checks/neighborhood_cross.py) · [Lean steps](lean/Cloning/Neighborhood.lean)
- **[Rechecking the endpoints in two-copy quantum cloning](paper/retest.pdf)** proves a sharp bound when the accepted endpoint vectors incur no loss on the second steps of four additional tests. It gives a quantitative comparison in both directions with single failures near equality. [LaTeX](paper/retest.tex) · [Source archive](paper/arxiv/retest.tar.gz) · [Complex checks](checks/retest.py) · [Exact derivative](checks/endpoint_slope.py) · [Lean steps](lean/Cloning/Retest.lean)
- **[Private records near equality in two-copy quantum cloning](paper/records.pdf)** deduces common records on the two private registers from the single-failure mass and the distance to the cubic quotient. It gives an exact criterion for applying functions of the log Schmidt coefficients privately. [LaTeX](paper/records.tex) · [Source archive](paper/arxiv/records.tar.gz) · [Checks](checks/records.py) · [Lean steps](lean/Cloning/Records.lean)
- **[A linear bound for single Bell failures in two-copy cloning](paper/failures.pdf)** bounds any excess over the cubic score by $7m/4$, where $m$ measures single failures in a second pair of Bell tests. It also gives the attained threshold at $m=0$ for every local Bell dimension and a necessary relation between the two lists of Schmidt coefficients near equality. [LaTeX](paper/failures.tex) · [Source archive](paper/arxiv/failures.tar.gz) · [Peng’s subsequent bound](https://gist.github.com/Magicalliuning/b2160c09edb9c4d16c761066b38007fa/92d88c2d2efa1e4300b1d23dd72140d803907c0e) improves $7/4$ to $1$ for qubits. [Exact checks](checks/failures.py) · [Lean steps](lean/Cloning/Localization.lean)

- **[A signed incidence matrix for two-copy quantum cloning](paper/permutations.pdf)** replaces the players’ channels by four permutations followed by a fixed decoder. The score optimized over inputs is $\|M\|^2/64$ for a rectangular matrix with four signs per row and sixteen per column. Taking the supremum over sizes recovers the unrestricted value. Section 6 proves a strict loss for any fixed bound on the integer amplitudes of the input before normalization. [LaTeX](paper/permutations.tex) · [Source archive](paper/arxiv/permutations.tar.gz) · [Exact checks](checks/permutations.py) · [Lean steps](lean/Cloning/Incidence.lean) · [Integer lemmas](lean/Cloning/Alphabet.lean)

- **[Three questions in the two-copy quantum cloning game](paper/faces.pdf)** determines the optimum for all distributions on at most three questions, in every common dimension $D\ge2$. For qubits and uniform sampling from $01,10,11$ the value is $(1+\cos(\pi/9))/3$. A finite strategy attains it. [Section 4](paper/faces.pdf#page=6) characterizes complex overlaps and gives a semidefinite test for lists of accepted vectors with common responses on $01,10,11$. A failure always shows up on one linear combination from each mixed list and two from the endpoint list. For all four uniform questions, a positive Gram matrix with each triple separately realizable can reach $0.577956458392241\ldots$. This equals the optimum of [Liuning Peng’s earlier scalar relaxation](https://gist.github.com/Magicalliuning/07934432379ae86d8ad68889e83bc37a/d2d8e202d38cfe2b7b247395af8b6a5ff2d32aa6), even though his test allows some signs excluded by the new criterion. Both optima exceed the upper bound on the game. [LaTeX](paper/faces.tex) · [Source archive](paper/arxiv/faces.tar.gz) · [Exact checks](checks/faces.py) · [Weighted theorem](lean/Cloning/FaceRoot.lean) · [Necessary disk inequality](lean/Cloning/Disk.lean)
- **[Polynomial matrix bounds for two-copy quantum cloning](paper/prices.pdf)** proves that, at each fixed degree, one finite semidefinite program tests all choices of the opponent’s dimension and operators. Its limit is a commuting-operator value. We transfer the upper certificate to this model. At the threshold $0.575125$, some finite degree works uniformly. Yet on one opponent in dimension 4000 every feasible tuple contains a matrix at operator-norm distance greater than $1/69$ from the quadratic span. [LaTeX](paper/prices.tex) · [Source archive](paper/arxiv/prices.tar.gz) · [Witness](checks/quadratic.json.gz) · [Primary verification](checks/quadratic.py) · [Second verification](checks/quadratic_cross.py)
> **Status (INV-099, cleared with scope).** Nazeeh Abdul-Hadi's preprint 'Schmidt spectra in the two-copy quantum cloning game' gives necessary conditions on the Schmidt coefficients of the mixed-branch vectors in the two-copy quantum cloning game. With rational certificates, it shows that the score is strictly below 0.574815 when the largest-to-smallest ratio of the positive coefficients is at most 17/12 (or 13/10 after separate normalization of each branch), which rules out two rank-one mixed branches reaching the known cubic score τ/16 ≈ 0.574815. It also bounds the score through the dispersion of the coefficients and gives a necessary condition on every leading segment along optimizing sequences. It builds on Liuning Peng's single-gate reduction and earlier rank-one and Schmidt-tail results. The exact value remains open. Lean checks supporting inequalities and the numerical margins, not the full argument.

- **[Schmidt spectra in the two-copy quantum cloning game](paper/schmidt.pdf)** gives an exact four-setting formulation with eight output labels on each side. Pool the positive Schmidt coefficients of the two mixed branches after contracting the tested Bell pairs. The score is below $0.574815$ for a ratio of largest to smallest at most $17/12$, or below $0.574625$ for equal positive entries. If each nonzero list is normalized separately before pooling, a ratio at most $13/10$ gives the first bound. This rules out two rank-one mixed branches at the cubic score. [LaTeX](paper/schmidt.tex) · [Source archive](paper/arxiv/schmidt.tar.gz) · [Rational check](checks/centered.py) · [Independent check](checks/centered_cross.py)

The following review applies to the [earlier 173-orbit version](https://github.com/nazeeh111/open-physics/blob/b4bcba3a18113888abb1ed5f4261f9fa11dcac9d/problems/two-copy-cloning/paper/variational.pdf). The 254-orbit revision below supersedes that bound.

> **Status (INV-100, cleared with scope).** Nazeeh Abdul-Hadi's preprint 'Variational bounds for two-copy quantum cloning' proves that the unrestricted value of two parallel copies of the two-player quantum cloning game is at most 5749500014697400826842006797/10^28 < 0.574950002, and hence below 23/40, using joint variations of the response gates and accepted vectors together with an exact integer certificate. Together with the known cubic strategy of value τ/16 ≈ 0.574815156 (Xiang, Patel; three-cycle construction attributed to skippyssk), this leaves a gap of about 0.0001348, and the exact value remains open. The argument uses the joint second-variation method of Liuning Peng, who credits npnelson. Lean checks the numerical implication under explicit hypotheses; the certificate expansion is checked by separate exact programs.

- **[Variational bounds for two-copy quantum cloning](paper/variational.pdf)** proves the underlying bound $0.57489967820815510037988332663125$. It combines simultaneous variations of the local gates and accepted vectors with projections inside Pauli word products. Two three-question inequalities show that each averaged branch carries between $7/32$ and $9/32$ of the mass in the limit. Two integer expansions [agree](certificate/replay.txt) on all 345,296 coefficients before rational elimination. Of these, 238,130 are nonzero. [LaTeX](paper/variational.tex) · [Source archive](paper/arxiv/variational.tar.gz) · [Certificate](certificate/README.md)
- **[Clifford responses in the two-copy quantum cloning game](paper/clifford.pdf)** proves the exact value $\theta/16=0.5722251821\ldots$ for Clifford responses with any initial state, where $\theta$ is the largest real root of $t^4-17t^3+88t^2-156t+72$. A three-bit parity encoding attains it. The upper bound applies whenever the local tested Pauli observables commute or anticommute in pairs. The paper bounds the score when these relations hold approximately. [LaTeX](paper/clifford.tex) · [Source archive](paper/arxiv/clifford.tar.gz) · [Exact check](checks/clifford.py)
- **[Block permutations in the two-copy quantum cloning game](paper/blocks.pdf)** proves the sharp score $\tau/16$ for mixed responses permuting physical address subspaces, with arbitrary unitaries inside them. This includes all permutations with phases in a common product basis after the endpoint responses have been made identities. For general mixed unitaries within operator norm $\varepsilon$ of such gates the score is at most $\tau/16+50190\,\varepsilon^2$. [LaTeX](paper/blocks.tex) · [Source archive](paper/arxiv/blocks.tar.gz) · [Exact check](checks/blocks.py)
> **Status (INV-089, cleared with scope; superseded by the variational bound).** Nazeeh Abdul-Hadi's preprint 'Gram matrices of accepted vectors in the two-copy quantum cloning game' gives an upper bound of 1438267792472806888417546931/2500000000000000000000000000 ≈ 0.575307117 on the unrestricted two-copy value of the quantum cloning game of Colisson Palais, Escolà-Farràs and Speelman, using Gram positivity and an exact integer certificate. The exact value remains open. The bound is weaker than the bound later proved in the same repository by a variational certificate (≈0.574950002) and than a reported bound of 0.57524568562765334 by Liuning Peng. Lean checks the numerical implication from the certificate totals, but not the certificate expansion itself.

- **[Gram matrices of accepted vectors in the two-copy quantum cloning game](paper/accepted.pdf)** proves the earlier upper bound $0.5753071169891227553670187724$ using Gram positivity and exact identities. Starting a word at a vector accepted by a specified Bell test gives exact reductions at both ends of a matrix element. The final proof uses an integer sum of squares and a rational bound on all remaining coefficients. [LaTeX](paper/accepted.tex) · [Source archive](paper/arxiv/accepted.tar.gz) · [Certificate](certificate/README.md)
- **[Bell-test compatibility in the two-copy quantum cloning game](paper/compatibility.pdf)** gives an alternative proof of [Magicalliuning’s result](https://gist.github.com/Magicalliuning/aea098e66946a274e83fe2e06cb9a87a/5e35bb21874f85697d043c28662714644106d32d) that the optimum is exactly $\tau/16$ if, for each player and each coordinate, that player's two pulled-back single Bell projections for that coordinate commute. Coupling between the outputs is allowed. One private qubit per player suffices. With trivial private registers the compatible optimum is exactly $(5+\sqrt{17})/16$. A quantitative estimate applies to arbitrary responses. [LaTeX](paper/compatibility.tex) · [Source archive](paper/arxiv/compatibility.tar.gz) · [Lean coverage](lean/README.md)
- **[Fixing one player in the two-copy quantum cloning game](paper/fixed.pdf)** proves the sharp value $9/16$ if one player’s two tested channels on the mixed challenges $01,10$ are marginals of a common channel. The other player remains unrestricted, as do both endpoint responses. To reach the cubic score, each player’s two mixed Bell projections must have a commutator of norm greater than $0.1787$. Applied to either normalized mixed accepted vector, the commutator must give a vector of norm greater than $0.1616$. The paper also gives an equivalent formulation by three projective measurements and a semidefinite program for each fixed triple. [LaTeX](paper/fixed.tex) · [Source archive](paper/arxiv/fixed.tar.gz)

## The unrestricted question

The referee and the two players share any state on two referee qubits and two finite player systems. The referee draws a uniform pair of bits independently of this state. Each player sees the whole pair and uses a local channel to return two qubits, with no communication. On coordinate $j$ the referee tests $R_j$ with Alice's output for a zero and Bob's for a one. Both projections onto $(|00\rangle+|11\rangle)/\sqrt{2}$ must pass. There is no restriction on the initial referee marginal.

The missing step is to match the upper bound and an achievable score for arbitrary coupled channels. Neither the four commutations nor the address pairing is known to hold for an optimizing sequence. In the array formulation in [Fixing one player](paper/fixed.pdf), equation (16), a proof that the cubic value is optimal requires an estimate uniform over all finite measurement triples. The dimension bound on Bob depends on the dimension on Alice’s side. Equation (14) of the compatibility paper is an equivalent operator inequality for proving the cubic value. Section 8 bounds a possible improvement by a defect measured on four vectors. There is no argument here forcing that defect to vanish. The [route log](ROUTES.md) gives a checkable obstruction to extending one part of the proof.

### A necessary condition for a gain

Take a unit input and its four projected vectors, retaining the private systems and pulling each successful vector back to input coordinates. For $01$ and $10$ recheck these vectors with a different pair of tests. On a bit going to Alice use the corresponding output of her $00$ decoder. For Bob use his $11$ decoder. Let $m$ be the squared norm with exactly one failure in these rechecks, summed over both mixed questions and divided by the sum of squared norms of all four projected vectors. We assume positive total mass here.

[Theorem 1.1](paper/failures.pdf#page=2) bounds the original score by $\tau/16+7m/4$. It improves the earlier term $35m/16+m^{3/4}/2$ of [Liuning Peng](https://gist.github.com/Magicalliuning/5a684f7734c7ba735bf648c7bcc5634c/2c41654d395b51a5da307f1cd5a14ad113cee49f). The positive coefficient leaves a possible gain at $m>0$. [Peng's later estimate](https://gist.github.com/Magicalliuning/b2160c09edb9c4d16c761066b38007fa/92d88c2d2efa1e4300b1d23dd72140d803907c0e) reduces the coefficient to $1$ for qubits.

Split $m=m_A+m_B$ according to who passes alone. If the strategy gains $\epsilon>0$ over $\tau/16$, then [the one-sided estimate](paper/oneway.pdf) gives

$$
m_A\ge \left(\frac{\epsilon+m_B/16384}{14}\right)^3,\qquad
m_B\ge \left(\frac{\epsilon+m_A/16384}{14}\right)^3.
$$

Both types of error must therefore occur. At the cubic score, if either type is absent then both are absent.

At $m=0$ and the cubic score, take the Schmidt coefficients on the two accepted mixed branches, placing each referee qubit on the side of its selected player. Pool the lists. [Theorem 6.1](paper/failures.pdf#page=9) shows that they split into triples $x,x,2x/(\tau-4)$ with $x>0$. The two equal entries come from simultaneous passes in the rechecks. The third comes from simultaneous failures. The theorem also bounds the change in weighted sums of functions of the logarithms near equality, without a rank assumption.

### What near equality forces

For accepted vectors $h_f$ use the quotient $W=\|\sum h_f\|^2/(4\sum\|h_f\|^2)$ and set $\eta=m+|W-\tau/16|$. Remove the two standard pairs from each simultaneous pass on a mixed question, leaving two free qubits in position order and the two private registers. The remaining vectors agree up to $O(\sqrt{\eta})$ when the sum of the four original squared norms is one.

[Theorem 1.1](paper/records.pdf#page=2) gives distance $O(\eta^{1/12})$, after private isometries and normalization, to a sum of product qubit states labeled coherently on both private registers. At $\eta=0$ those labels already exist on the original registers. This conclusion uses [Peng's concept of records](https://gist.github.com/Magicalliuning/10123a36c0713a140e591285ab7982c4/fc4f7e79a44f43f6b485811c1d7e7b1df27e925a) without assuming an aligned reference or saturation of separate support bounds.

[Theorem 1.2](paper/records.pdf#page=2) describes when a bounded real function of the base-two log Schmidt coefficient acts on this normalized free vector with error $O(\sqrt\eta)$ using either private register alone. It must be Lipschitz up to $-1/2$ from below and differ from its boundary value by at most a constant times the distance from the right. These conditions suffice in both partitions. Smoothness on the unbounded half-line by itself is insufficient.

### Starting from the endpoint vectors

At 00, apply Bob’s test for 01, then Alice’s test for 01. Repeat for 10. At 11 start with Alice’s test instead. Write $n$ for the fraction of the total first-step mass lost on the second steps. Each first step is rescaled by the Bell dimension to preserve the source norm.

[Theorem 1.1](paper/retest.pdf#page=3) bounds the excess of the accepted-vector quotient over the benchmark by a constant times $\sqrt n$, with a deduction for disagreement between the two vectors reaching each mixed question. The exact maximum at $n=0$ is the benchmark in every Bell dimension. The accepted mixed vectors can be arbitrary in their actual passing spaces.

For sequences tending to the benchmark, [Theorem 1.2](paper/retest.pdf#page=3) shows that $n$ tends to zero exactly when the single-failure mass in the opposite order tends to zero. For individual choices the two zero conditions can differ. [Section 6](paper/retest.pdf#page=10) states the unresolved sign test in endpoint coordinates. A one-qubit private rotation gives a [counterexample](checks/endpoint_slope.py) to a linear bound on each cross term separately. The new paper uses $m$ for disagreement and $m_{\rm st}$ for the earlier single-failure mass.

### Endpoint agreement and the referee state

Suppose the first steps from the two endpoints give the same vector at each mixed question. [Theorem 1.1](paper/trines.pdf#page=2) determines the optimal score when each endpoint has probability $p$ and each mixed question has probability $1/2-p$, for every $0<p<1/2$. At uniform questions this includes equality with $n=0$, by the earlier recheck theorem. A [weighted example](paper/trines.pdf#page=15) separates the two conditions. At $p=7/48$ both first steps can pass both rechecks and still disagree. The resulting physical score $304549/489408$ exceeds the agreement optimum $119/192$.

The classification permits unused private dimensions. In each occupied pair the two players each use eight dimensions. The referee rotations may differ across pairs. At equality the two single-qubit referee marginals are maximally mixed. The [joint marginal](paper/trines.pdf#page=3) ranges over a ball in the sum of the singular values of the real $3\times3$ correlation matrix. Its radius for uniform questions is $0.14688476\ldots$. This is a consequence of the extra hypothesis. The original game allows all referee marginals.

[Equation (15)](paper/trines.pdf#page=8) is an equivalent inequality in arbitrary dimension. An unrestricted improvement over the cubic strategy would require a violation with at least one projection error. [Proposition 7.1](paper/trines.pdf#page=14) gives a further necessary test when the unprojected matrix on one side commutes with its frame.

[Section 8](paper/trines.pdf#page=17) gives a limitation on upper bounds. Even a scalar cubic polynomial chosen after seeing all the gates and the endpoint vector cannot certify $0.5748311$ by majorizing the mixed inverse on its spectrum. The [exact test](checks/cubic_majorant.py) computes four moments on each of two sets of gates and combines them with private flags. The actual inverse gives a strict inequality in the other direction on the same vector at the benchmark.

### An equivalent integer inequality

Theorem 1.1 of [the signed matrix paper](paper/permutations.pdf) gives a specific target. For all dyadic sizes and all four choices of permutations together, prove $M^\top M\preceq 4\tau I$. A failure would give a finite strategy above the cubic score. Corollary 4.1 detects such a failure using only integer arithmetic. The matrices grow with the dimension of the strategy being approximated. Convergence by itself gives no upper bound on the size needed for a desired score.

Write $\omega[K]$ for the supremum over the same permutations with input amplitudes proportional to integers of magnitude at most $K$. [Theorem 6.1](paper/permutations.pdf#page=7) gives, for $K\ge2$,

```math
\frac{1}{606208K^4}\le\omega_2-\omega[K]
\le\frac{\omega_2}{K^2}\left(\frac{\log K}{3}+\frac{1}{\log K}\right).
```

The left inequality also holds at $K=1$. Each $\omega[K]$ still involves arbitrarily large finite permutations.

## Which spectra could approach the optimum?

For the two mixed challenges, keep the local environments in a unitary dilation and contract the tested pairs with the two Bell vectors. Pool the positive Schmidt coefficients of the two remaining vectors, sort them in decreasing order and normalize the whole list to squared sum one. Write it as $x_1,\dots,x_n$. For every $1\le r\le n$, put

$$
d_r=\sum_{i\le r}(x_i-\bar x_r)^2+13\sum_{i>r}x_i^2,\qquad
\bar x_r=\frac1r\sum_{i\le r}x_i .
$$

By [Theorem 8.1](paper/schmidt.pdf#page=15), a strategy scoring $p\ge4/7$ satisfies $\sqrt{d_r}+8\sqrt{\omega_2-p}>\sqrt{7/1000}$ for every $r$. Thus along any optimizing sequence the lower limit of $\min_r d_r$ is at least $7/1000$. At $r=n$, the direct implication $d_n\le4/625\Rightarrow p<0.5748125$ follows from [Theorem 6.1](paper/schmidt.pdf#page=12).

## What can the interval decide?

For the strongest bound, start with the [large signed comparison](certificate/expanded/README.md) then verify the [accepted inputs](certificate/increments/README.md), [retained squares](certificate/retained/README.md), [short words](certificate/short/README.md) and [the multiplier test](certificate/orbits/README.md). Use a C++17 compiler supporting signed 128-bit integers and Node.js with BigInt. The large calculation can take hours.

```sh
set -e
python3 -IBu checks/strategies.py
python3 -IBu certificate/expanded/bound.py --reverse > primary.log
python3 -IBu certificate/expanded/direct.py > direct.log
python3 -IBu certificate/expanded/debits.py --reverse > pivots.log
python3 -IBu certificate/expanded/finite.py > finite.log
python3 -IBu certificate/expanded/tables.py --logs primary.log finite.log
python3 -IBu checks/signed_trial.py --logs primary.log finite.log
python3 -IBu checks/commutators.py --logs primary.log finite.log
python3 -IB certificate/increments/test_increments.py
python3 -IBu certificate/increments/check.py --logs primary.log finite.log
node certificate/increments/replay.mjs
python3 -IB certificate/retained/test_retained.py -v
python3 -IBu certificate/retained/check.py --logs primary.log finite.log
python3 -IBu certificate/retained/replay.py
python3 -IB certificate/short/test_short.py -v
python3 -IBu certificate/short/check.py
python3 -IB certificate/orbits/compare.py --both
python3 -IB certificate/orbits/test.py -v
```

Use [compare.py](certificate/orbits/compare.py) with `--threshold` for the [current interval](checks/interval-orbits.json). The `--tables` option checks the pinned tables without expanding the squares. [commutators.py](checks/commutators.py) checks the [earlier comparison and finite lengths](checks/interval-commuting.json). Use [signed_trial.py](checks/signed_trial.py) for the [earlier signed comparison](checks/interval-signed.json). The short-word calculation uses the earlier verified table and recomputes its signed coefficients through length four. The transcript comparison is separate. The last two commands check the earlier strict trial comparison at $0.5748897384$. The first of those checks only the inputs and the second expands the factors in both elimination orders. Use `--extended` separately for the [previous calculation](certificate/extended/README.md).

```sh
python3 -IB certificate/orbits/compare.py --tables --threshold 0.57488965882107157465 --threshold 0.57488965882107157466 --threshold 0.57488966429 --threshold 0.57488966429732550
python3 -IB checks/interval.py --projected --inputs-only
python3 -IBu checks/interval.py --projected --threshold 0.57485 --threshold 0.5748897384 --threshold 0.57489157
```

The earlier 254-family calculations are also reproducible. The following quick check reconstructs the eight-qubit strategy, verifies the two cubic quotients, brackets the root, hashes the earlier certificate and checks its input cost.

```sh
python3 -IB checks/interval.py --inputs-only --diagonal
```

For the 254-family bound use `--diagonal` and a C++17 compiler with signed 128-bit integers. The first check stops before expansion. To compare several thresholds, share one expansion or add `--from-ledger` to start from the signed coefficients computed by both implementations. Without `--diagonal` the script replays the earlier bound using Python alone.

```sh
python3 -IB checks/interval.py --diagonal --threshold 0.5748 --threshold 0.57485 --threshold 0.5748993 --threshold 0.5749 --threshold 23/40
```

| Threshold | Conclusion about the unrestricted value |
| --- | --- |
| 0.5748 | Strictly above, by the achievable strategy |
| 0.57485 | Unresolved |
| 0.57488965882107157465 | Unresolved |
| 0.57488965882107157466 | Strictly below, by the multiplier test |
| 0.57488966429 | Strictly below, by the same test |
| 0.57488966429732550 | Strictly below, by the same test |
| 0.57488966429732551 | Strictly below, by the signed short-word bound |
| 0.5748896643 | Strictly below, by the same bound |
| 0.57488966817 | Strictly below, by the same bound |
| 0.57488966817958473 | Strictly below, by retaining projected squares |
| 0.57488966818 | Strictly below, by the same estimate |
| 0.574889736596 | Strictly below, by the same estimate |
| 0.57488973659604 | Strictly below, by varying accepted inputs |
| 0.574889736597 | Strictly below, by the same comparison |
| 0.5748897383 | Strictly below, by the same comparison |
| 0.574889738304 | Strictly below, by the same comparison |
| 0.57488973830424 | Strictly below, by the sharper endpoint mass estimate |
| 0.574889738305 | Strictly below, by the same estimate |
| 0.574889738306 | Strictly below, by the signed estimate with differentiated rotations |
| 0.57488973831 | Strictly below, by both signed estimates |
| 0.57488973839999999999 | Strictly below, by both signed estimates |
| 0.5748897384 | Strictly below, by both shifted-square calculations |
| 0.57489157 | Strictly below |
| [Previous exact endpoint](paper/correction.pdf) | Strictly below |
| 0.574891572 | Strictly below, also by the earlier correction |
| 0.5748993 | Strictly below, using the six matrices |
| 0.57489967820815510037988332663125 | Strictly below, by either residual comparison |
| 0.5749 | Strictly below, by either elimination |
| 23/40 = 0.575 | Strictly below, by the variational certificate |

The gap $U-\tau/16$ lies strictly between **0.00007450261544110677** and **0.00007450261544110678**. For the [short-word comparison](checks/interval-short.json) it was strictly between 0.00007450809169504211 and 0.00007450809169504212. For the [first projected-square estimate](checks/interval-retained.json) it was strictly between 0.00007451197395426211 and 0.00007451197395426212. For the [accepted-input comparison](checks/interval-increments.json) it was strictly between 0.00007458039040625929 and 0.00007458039040625930. For the [rounding bound](checks/interval-commuting.json) the gap was strictly between 0.00007458209860789825 and 0.00007458209860789826. For the [earlier signed estimate](checks/interval-signed.json) the gap was strictly between 0.00007458209985164681 and 0.00007458209985164682. At the earlier trial value the gap was strictly between 0.00007458219436953211 and 0.00007458219436953212. This measures the separation of the proofs. The actual advantage over the achievable score could be zero. The previous [signed correction](paper/correction.pdf) had a gap strictly between 0.00007641545246843718 and 0.00007641545246843719.

Use `--json` for one record on standard output. Progress goes to standard error. The [current comparisons](checks/interval-orbits.json) use the strict rational upper bound $U$. The [twenty earlier comparisons](checks/interval-short.json) use the short-word bound. [Reproduce this record](certificate/short/README.md#recompute-the-coefficients) with or without the large calculation. The [eight signed comparisons](checks/interval-signed.json) use an earlier bound. Four earlier records follow. The [fourteen comparisons](checks/interval-projected.json) include the strict endpoint and its two neighbors at precision $10^{-20}$. The [eleven comparisons](checks/interval-extended.json) use the full signed correction. They include the exact upper fraction and two thresholds separated by less than $10^{-40}$ near the cubic score. The [ten comparisons](checks/interval-diagonal.json) use the signed coefficient list and the diagonal check. The [earlier eight comparisons](checks/interval-example.json) include a fresh expansion of the factors. All four give exact fractions and test two points within the printed precision of the lower bound. [Reproduce all four records](certificate/README.md#replay-the-interval-receipt)

## Reproduction

Run in this directory with Python 3.10 or later. The Clifford and two direct expansion checks, as well as the optional finite-rotation replay, use Clang++ with C++17 support. The diagonal check requires a C++17 compiler with signed 128-bit integers. The private-record, endpoint recheck, complex quaternion, numerical parity, numerical one-sided recheck and numerical fourth-label examples use NumPy. The independent length-three and fourth-label checks use Node.js with BigInt support. The remaining commands use the standard library.

```sh
python3 -IB checks/frame.py
python3 -IB checks/fourth/tests.py
python3 -IB checks/reflections/test.py
python3 -IB checks/decoders/test.py
python3 -IB checks/strategies.py
python3 -IB checks/score.py
python3 -IB checks/channels.py
python3 -IB checks/faces.py
python3 -IB checks/permutations.py
python3 -IB checks/failures.py
python3 -IB checks/oneway.py
python3 -IB checks/oneway_numeric.py
python3 -IB checks/cosines/crossed.py
python3 -IB checks/cosines/check.py
node checks/cosines/replay.mjs
python3 -IB checks/cosines/negative.py
python3 -IB checks/cosines/crossed_test.py
python3 -IB checks/cosines/physical.py
for rule in separate joint
do
    python3 -IB checks/pairs/check.py "$rule"
    node checks/pairs/replay.mjs "$rule"
    python3 -IB checks/pairs/physical.py "$rule"
done
python3 -IB checks/completion/check.py
node checks/completion/replay.mjs
python3 -IB checks/completion/physical.py
python3 -IB checks/routing/check.py
node checks/routing/replay.mjs
python3 -IB checks/routing/physical.py
python3 -IB checks/records.py
python3 -IB checks/retest.py
python3 -IB checks/trine_game.py
python3 -IB checks/trine_frames.py
python3 -IB checks/cubic_majorant.py
python3 -IB checks/neighborhood.py
python3 -IB checks/neighborhood_cross.py
python3 -IB checks/transverse.py
python3 -IB checks/transverse_cross.py
python3 -IB checks/test_transverse.py
python3 -IB checks/twoblock_test.py
python3 -IB checks/regularity.py
python3 -IB checks/private.py
python3 -IB checks/private_cross.py
python3 -IB checks/private_example.py
python3 -IB checks/test_private.py
python3 -IB checks/rotation.py
python3 -IB checks/address.py
python3 -IB checks/supports.py
python3 -IB checks/supports_cross.py
python3 -IB checks/test_supports.py
python3 -IB checks/parity.py
python3 -IB checks/parity_numeric.py
python3 -IB checks/readouts.py
python3 -IB checks/readouts_game.py
python3 -IB checks/readouts_lean.py
python3 -IB checks/readouts_limit.py
python3 -IB checks/supportweights.py
python3 -IB checks/omit_difference.py
python3 -IB checks/frame_price.py
python3 -IB checks/spectral.py
python3 -IB checks/purifications.py
python3 -IB checks/directions.py
python3 -IB checks/directions_cross.py
python3 -B checks/directions_polar.py
python3 -IB checks/pinching.py
python3 -IB checks/pinching_cross.py
python3 -IB checks/matching.py
python3 -IB checks/matching_cross.py
python3 -IB checks/matching_arrays.py
python3 -IB checks/one_position.py
python3 -IB checks/one_position_cross.py
python3 -IB checks/quadratic.py
python3 -IB checks/quadratic_cross.py
python3 -IB checks/bell_lift.py
python3 -IB certificate/variational.py
python3 -IB checks/reprice.py --ledger
python3 -IB checks/reprice.py --rotations
python3 -IB checks/diagonal.py --direct --reverse
python3 -IB checks/test_extended_interval.py
python3 -IB checks/test_projected_interval.py
python3 -IB checks/scalar_multiplier.py
python3 -IB checks/isolated.py
python3 -IB checks/array_rank.py
python3 -IB checks/array_rank_cross.py
python3 -IB checks/array_rank_exact.py
python3 -IB checks/array_rank_examples.py
python3 -IB checks/array_joint.py
python3 -IB checks/bell3.py
node checks/bell3_cross.mjs --translations
python3 -IB checks/signed_trial.py
python3 -IB checks/test_signed_trial.py
python3 -IB checks/test_commutators.py
python3 -IB checks/rounding.py
python3 -IB checks/levels/spectra.py
node checks/levels/spectra_cross.mjs
python3 -IB checks/levels/test_spectra.py
python3 -IB checks/trial_moments.py
python3 -IB checks/moments.py
python3 -IB checks/moments_cross.py
python3 -IB checks/moments_source.py
python3 -IB checks/price_family.py
python3 -IB checks/angles.py
python3 -IB checks/angles_designated.py
python3 -IB checks/angles_cross.py
python3 -IB checks/angles_lean.py
python3 -IB checks/angles_game.py
python3 -IB checks/qubit.py
python3 -IB checks/qubit_witness.py
python3 -IB checks/qubit_cross.py
python3 -IB checks/qubit_orientation.py
python3 -IB checks/shifts.py
python3 -IB checks/shifts_cross.py
python3 -IB checks/shifts_lemmas.py
python3 -IB checks/shifts_game.py
clang++ -std=c++17 -O3 checks/shifts_tree.cpp -o "${TMPDIR:-/tmp}/cloning_tree"
"${TMPDIR:-/tmp}/cloning_tree"
python3 -IB checks/test_diagonal.py
python3 -IB certificate/verify.py certificate/accepted.json.gz
python3 -IB checks/hermite.py
python3 -IB checks/blocks.py
python3 -IB checks/array_example.py
python3 -IB checks/endpoints.py
python3 -IB checks/schmidt.py
python3 -IB checks/schmidt_cross.py
python3 -IB checks/centered.py
python3 -IB checks/centered_cross.py
python3 -IB checks/clifford.py
python3 -IB checks/variational_direct.py
python3 -IB checks/direct.py
```

The position checks first treat both players with fixed positions by [interval elimination](checks/matching.py) and [complementary minors](checks/matching_cross.py). The [one-sided proof](paper/matching.pdf#page=9) uses four matrices of orders 20, 20, 16 and 16 at each of three contacts. The [primary code](checks/one_position.py) uses integer intervals. The [independent code](checks/one_position_cross.py) reads the table from the TeX source, bounds the error in solving the equations and tests all 216 trailing principal minors after subtracting error bounds. [Array tests](checks/matching_arrays.py) include unequal dimensions, setting shifts and attaining examples. See [scope in Lean](lean/README.md#fixed-positions-in-the-four-setting-problem).

The quadratic example uses a $500\times500$ integer Gram matrix. The two verifiers check positivity by a triangular factor and by exact leading minors in four character spaces, then test the moment equations and the objective in different coordinates. The [Bell lift check](checks/bell_lift.py) expands the inverse gates on both output bits for all 64 output sectors.

The [regularity checks](checks/regularity.py) verify the three thresholds, sixteen signed probes, four coefficient polynomials, interpolation tests through 64 nodes and the phase compression for two noncommuting amplitude matrices. Changing the sign of the phase term breaks the example.

The [two-direction check](checks/directions.py) reads the coefficients from the paper and verifies the moment constraints, kernels and 498 positive pivots. A [separate reconstruction](checks/directions_cross.py) derives the forms from the printed rules. A [third check](checks/directions_polar.py) recovers 3,576 upper triangular entries by evaluating the quadratic forms on sums of basis vectors.

The [product-input verifier](checks/array_rank.py) checks five positive forms by integer intervals. A [second calculation](checks/array_rank_cross.py) checks the inverse and the pivots independently. A [third](checks/array_rank_exact.py) verifies all 200 coefficient equations in a polynomial quotient ring. The [examples](checks/array_rank_examples.py) include the support enumeration. The [rank-two test](checks/array_joint.py) checks the weaker vanishing condition, the scalar reductions and a direct example. The [scalar multiplier example](checks/scalar_multiplier.py) concerns a [failed proof method](ROUTES.md#a-scalar-multiplier-in-the-four-setting-test).

The two [trace calculations](paper/moments.pdf#page=7) use Python 3.10 or later without external libraries. One uses signed minors and the other checks all 625 ordered traces. The source comparison parses the printed inputs and the constants in Lean. The [test of a family of prices](checks/price_family.py) checks a separate [obstruction](ROUTES.md#a-fifteen-parameter-family-of-prices-for-orthogonal-records) with the full endpoint penalty. Its directions need not be physical records.

The [interval check for the flips](checks/angles.py) verifies 45 strictly positive Bernstein coefficients. For [designated players](checks/angles_designated.py) both choices of the player at the second question are covered. The [second calculation](checks/angles_cross.py) changes polynomial basis and eliminates the other two coordinates. The [sign list](checks/angles_lean.py) must match the 1,934 primitive triples checked in Lean. The [direct Bell tests](checks/angles_game.py) use NumPy.

The [readout verifier](checks/qubit.py) checks the 366 rectangles in the [two-angle cover](checks/qubit.json.gz). The [second verifier](checks/qubit_cross.py) works from sector addresses and checks the smaller caps by subdivision. The [witness](checks/qubit_witness.py) uses rational rotations. The [complex examples](checks/qubit_orientation.py) require NumPy and test the adjoint conventions.

The [finite-shift examples](checks/shifts.py) are checked by a [separate matrix calculation](checks/shifts_cross.py) and [direct Bell contractions](checks/shifts_game.py). [Algebra checks](checks/shifts_lemmas.py) cover the transformations and numerical inequalities. The [tree program](checks/shifts_tree.cpp) brackets the depth-seven threshold by two integer sign tests.

The [two-dimensional example](checks/isolated.py) rules out [one allocation to a mixed question](ROUTES.md#bounding-one-mixed-question-separately).

The [price check](checks/pinching.py) verifies the rational brackets and correction thresholds. An [independent calculation](checks/pinching_cross.py) recovers the table and tests the explicit matrices. The thresholds describe a sufficient matrix comparison. They give no increase in the known achievable cloning score.

The [spectral checks](checks/spectral.py) use rational arithmetic to test the rotations, the invariant planes and discrete cosine orthogonality. A separate [four-column example](checks/purifications.py) shows why optimizing a purification separately for each overlap can give too high a value. See [the derivation](ROUTES.md#changing-one-purification).

The [parity checker](checks/parity.py) computes the largest cost over 32 mismatched label pairs, verifies the score and error bounds with rational arithmetic, and applies all four Bell projections to the 1,024 coordinates of the two-flag strategy in the cubic field. The [numerical check](checks/parity_numeric.py) tests the splitting and interference estimates on 40 complex examples, using both possible choices of player.

The [readout checker](checks/readouts.py) reads the coefficients directly from the [LaTeX source](paper/readouts.tex). It checks the 112 positive leading minors and two cost maxima, then uses exact cubic arithmetic to verify the angle theorem. For each choice of players, all 43 Bernstein coefficients are nonnegative and the right endpoint is strict. The [strategy test](checks/readouts_game.py) checks all 256 coordinates on all four questions. The [sign comparison](checks/readouts_lean.py) regenerates the 440 distinct positive triples checked by Lean. The [limit test](checks/readouts_limit.py) shows why the coefficients need to change to cover a wider angle interval. These four scripts use Python 3.10 or later with the standard library.

The [weight tests](checks/supportweights.py) require only Python 3.10 or later. They check 90 rational inputs, the mixed terms in all sixteen positions, equality on the plane, and the private transpose on a four-label example with incomplete supports. The [disagreement example](checks/omit_difference.py) checks both signs in the [failed extension](ROUTES.md#subtracting-the-full-readout-disagreement). The [frame test](checks/frame_price.py) checks a separate [obstruction to proofs using individual eigenvectors](ROUTES.md#replacing-a-spectral-basis-by-a-tight-frame).

The [address comparison](paper/addresses.pdf) uses 94 rational matrix tests of total order 6,682. The first program does elimination with downward bounds. The second takes the opposite pivot order and checks every division exactly. For a fast independent test run `node checks/supports_factor.cjs` with Node.js 20 or later. It proves strict diagonal dominance of each residual after subtracting an integer factor times its transpose. The [tests](checks/test_supports.py) include rectangular records, cancellation across private coordinates and deliberate errors in the data.

The [private measurement checks](checks/test_private.py) compare all 92 coefficient pairs with the printed tables and compare two constructions of the positive matrices entry by entry. The [constant-label example](checks/private_example.py) counts negative eigenvalues at the two rational endpoints. A separate [rotation](checks/rotation.py) rules out two estimates of the mixed overlap described in [the research notes](ROUTES.md).

The [array example](checks/array_example.py) goes from real matrices of unequal dimensions back to the original four responses, checking the endpoint penalty. The first two Schmidt verifiers reduce the coefficients by [rational elimination](checks/schmidt.py) and [orthogonal projection](checks/schmidt_cross.py). The second rejects a deliberately changed ordering of the rows. The exact data are [equal.json.gz](checks/equal.json.gz) and [spread.json.gz](checks/spread.json.gz). The centered tests add [window.json.gz](checks/window.json.gz) for the wider ratio and [dispersion.json.gz](checks/dispersion.json.gz) for the variance bound. The [second calculation](checks/centered_cross.py) rejects a shifted column and an incorrect slice order.

The [private-record check](checks/records.py) uses complex data to test the two transfer orders, both placements of the free qubits, noncommuting filters and the reversed order needed for the six Pauli measurements. It checks a family of lower bounds for the oscillatory multiplier using exact rational arithmetic. The matrix examples use floating point.

The [single-failure check](checks/failures.py) verifies the common input and all four projected vectors in dimensions 2 through 7 over the cubic quotient. It tests the transfer, the three weighted pairings, the swap and the comparison with a gate preserving the first site in dimensions 2 and 3 using fractions. It also tests unequal complex inputs and detects an incorrect conjugation on the second player.

The [one-sided check](checks/oneway.py) verifies both orientations of the recheck on the cubic strategy, examples with just one type of error, and the rational margins. The [numerical test](checks/oneway_numeric.py) checks the matrix estimates with incompatible measurements and compares the arrays with actual responses. The proof uses no numerical approximation.

For [mixing two labels](checks/pairs/README.md), the integer and interval programs each verify the two comparisons, including the exact null products and all 2,660 positive pivots across the two cases. The Python integer calculation also checks the quantitative margin. The NumPy program compares both forms with physical responses on every free input for 48 choices of gates.

For [arbitrary completions](checks/completion/README.md) the independent checks verify 14 kernel vectors and 662 positive pivots in a matrix of order 676. The integer test also verifies the quantitative margin, the Bell rechecks and the equality positions. A separate [physical test](checks/completion/physical.py) includes superpositions of both patterns with phases.

For the earlier [small-change result](checks/routing/README.md) the Python and Node.js verifiers build the two matrices independently for each table. One checks integer leading minors after a rigorous rounding step. The other takes interval Schur complements in reverse order. Both verify three independent null vectors and positive complements of orders 269 and 302. A separate [physical test](checks/routing/physical.py) compares the two forms on complex input spaces.

The [signed matrix check](checks/permutations.py) compares twelve full Bell projections with the sparse rule, including unequal local dimensions. It checks the decoder on two explicit orthogonal maps, the obstruction to block permutations, scalar estimates in Section 6 and every one of the 4,096 cubic eigenvector equations. Giving both players the same gates breaks 480 of these equations.

The [three-question check](checks/faces.py) tests sixteen choices of dimension and weights. It constructs the five Bell pairings, checks the two decoding isometries, applies encoded Bell projections, computes the score with fractions and checks rational brackets on both cubics of the paper. Gaussian integer tests in dimensions 2, 3, 4 and 7 check the phases, joint column isometry and all specified Gram blocks, including dependent lists. A signed example separates the two relaxations. A second example rules out testing a single endpoint direction at a time.

The [channel test](checks/channels.py) compares every output entry on a mixed state with input dimensions three and two. It detects both a transposed channel index and an incorrect sum over the environments.

The [strategy check](checks/strategies.py) reconstructs the two original characteristic polynomials, Patel's three-class quotient, the modified compatible gate, and the two-qubit strategy with no private register. Inverting the modified gate breaks the quotient with its fixed row labels. The [direct score check](checks/score.py) shows that this relabels the untested outputs and preserves every acceptance projector. Using identical gate families on the two players changes the projectors and drops the fixed-state score below $1/2$. The [certificate notes](certificate/README.md) specify the two independent calculations. [Lean instructions and coverage](lean/README.md) explain what is checked in the kernel.

Use `python3 paper/build.py compatibility accepted fixed blocks variational clifford schmidt prices faces permutations failures records retest neighborhood matching charges cyclic trines twolabels correction regularity private addresses spectral directions pinching projection product shifts qubit angles moments bellwords rounding levels increments supportweights readouts parity retained oneway routing completion pairs cosines realizations transfers decoders reflections orbits fourth` to extract the archived sources and build them in isolation with pdfLaTeX. Add `--match` for byte comparison on the same TeX distribution. Each archive has a single top-level source with its own references. The external certificate and checker are distributed separately here.

## Sources and credit

[Colisson Palais, Escolà-Farràs and Speelman](https://doi.org/10.4230/LIPIcs.TQC.2025.2) introduced the game. [Naig and Fenner](https://arxiv.org/abs/2608.00930v1) proved the original two-copy interval. [Chucheng Xiang](https://doi.org/10.5281/zenodo.25004547) identified the cubic strategy and its commuting tests. [Ronak Patel](https://github.com/ronak14p/two-copy-quantum-cloning-bound/tree/36b65a8decb1df7f700eb9398b5e58298096cb21) obtained the same score with permutations, the three-class quotient and a stronger upper certificate. [Magicalliuning](https://gist.github.com/Magicalliuning/8ddec46735b6663f0c617a4e298cca38/b6681c494f52cb47ac0bd0fc6f897e7fecd3debf) credits skippyssk with the three-cycle construction on the Left to Solve board. [The accompanying proofs](https://gist.github.com/Magicalliuning/aea098e66946a274e83fe2e06cb9a87a/5e35bb21874f85697d043c28662714644106d32d) credit npnelson for a one-player dual, and [the unrestricted certificate](https://gist.github.com/Magicalliuning/2e888413f2180e41f4529c9c96f147dc/481af588ebe3726710d0e48082cae8b3b1624d73) credits npnelson for signed Pauli words and stationarity. The modification here changes two unused addresses in Patel's gate. [Prior results and replay details](PRIOR.md) distinguish these contributions.

[Liuning Peng](https://gist.github.com/Magicalliuning/29210fab6a9801e6073ca78e8009239e/fe6cbe8d42b3f664302b8d4e69003bb85fac1c15) reduced the game to one real gate and one symmetric matrix. The spectral argument here starts with this reduction and gives a converse construction for the new array inequality.

These are research preprints by Nazeeh Abdul-Hadi. OpenAI Codex assisted with proof development, numerical searches, software, Lean formalization and writing. Independent Codex reviews included a separate integer elimination of the signed coefficients, a direct comparison of all 526 projected input rows, a mixed-state test of the channel model and a separate construction of the three-question decoders with Householder reflections. Further reviews of the signed matrix argument supplied a two-address transposition, independently reconstructed the cubic input and checked the rounding argument. Separate readings of the single-failure argument checked both versions of the estimate, a zero-mass edge case, the permutation construction and the Schmidt comparison. The private-record reviews supplied the oscillatory example, the cutoff argument for the bounded multipliers and an operator-norm clarification. A separate review checked the diagonal argument and tested the integer pivot rule on small matrices. The full runs then verified positivity in both orders. Two further reviews checked the signed correction, including the limiting argument, both fractions and the expansion in a different symmetry order. Reviews of the one-player private measurement argument reconstructed its matrices from the printed tables and checked its example by a smaller Gram matrix. Two further reviews checked the address restrictions. One verified the change of basis and equality examples. The other supplied the independent JavaScript verifier for the integer matrices. For the spectral paper one review checked the approximation and limiting arguments and a second independently reconstructed the examples. For the paper on two assigned directions, separate reviews checked the proof with rectangular records and reconstructed the numerical comparisons. For the paper on block-diagonal prices, two reviews found explicit matrices attaining the minimum missing entry. The second supplied a separate calculation of the correction traces. The reviews of the shifted squares contributed the cubic-field and small expansion tests. Reviews of the product-input argument supplied the independent coefficient calculation, support and example checks, and a rational parametrization for improving the lower example. Two reviews of the finite-shift proof contributed a finite-dimensional version of the separation argument, algebra checks, direct Bell projections and the signed tests on a tree of depth seven. For the two-qubit readouts one review checked the scalar proof and equality against direct Bell projections. Another supplied the independent interval and orientation checks and sharpened the one-player bounds. For the bit-flip result one review checked the printed tables, all four designations and operator cancellations. The other reconstructed the blocks and checked the private labels and approximation estimates. [The credit record](PRIOR.md) gives their scope. These were AI-assisted checks. Human peer review is still needed.

[Research plan and target statement](../../RESEARCH_PLAN.md#p17) · [QIQCOP record](https://qiqc-op.com/problem/op_f92f25883c32f923/)
