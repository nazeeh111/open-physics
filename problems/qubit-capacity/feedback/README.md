# How many feedback bits does a distilled ebit cost?

[Read the paper](main.pdf) · [Single-file LaTeX](main.tex) · [Exact checks](exact.py) · [Matrix checks](numerical.py) · [Main qubit problem](../README.md)

**Open Physics · Research draft · 1 January 2027**

Alice and Bob have arbitrarily many copies of a noisy entangled state. Alice can send classical messages for free. How much must Bob tell her to recover reliable Bell pairs?

**Whenever distillation is possible, one reply from Bob suffices to approach the minimum cost.** Bob can look through a list of candidate outputs and tell Alice which one to keep. The paper shows how to use imperfect candidates and proves a matching lower bound even when Bob can guide Alice through many rounds.

## Read the cost formula

The cost $\beta$ counts Bob's classical bits per reliable output ebit. An ebit is the entanglement in one perfect qubit Bell pair. The number of input copies per output ebit may diverge. Each protocol has a finite tree, uses a prefix code for Bob's messages at each public history and always returns a state. Timing, stopping and message lengths cannot convey uncharged information. The target dimension tends to infinity and the unconditional probability of passing the Bell projection tends to one.

For a single candidate let $d$ be the target dimension, $p$ the probability that Bob declares success and $f$ the probability of passing the Bell projection conditional on his success. Theorem 1 gives

$$
\beta=\inf_{df>1,\ p>0}\frac{\log_2(1/(pf))}{\log_2(df)} .
$$

The infimum runs over all finite blocks, Alice's successful local filters and Bob's trace-nonincreasing completely positive success maps. Alice can repeat her own filters for free. The same answer holds for expected and worst-case backward length. A finite value does not give an efficient copy count. Theorem 1 concerns a supply of states. The channel used in the formulas is a representation of the state after normalizing Alice's marginal.

For example, twirling two copies at total Pauli error probability $4873/20000$ and keeping a two-dimensional subspace gives Bob a pass probability of $0.771768172$ after Alice passes. The joint Bell contribution is $0.600594301$. Dividing the second number by the first gives the conditional score.

## Which result answers which question?

| Question | Result |
| --- | --- |
| What quantity measures feedback cost? | Theorem 2 gives the critical order $1+\beta$ for the sandwiched conditional Rényi entropy using the actual receiver marginal, uniformly over all preparations and lengths. |
| Can the decoder be removed from the optimization? | Theorem 6 uses the relative entropy of a changed state on the Schmidt space divided by the coherent information of the resulting state. |
| How is the cost related to transmission? | Theorem 8 gives $\xi\le\sigma\le\beta\le\xi/(1-\xi)$ for the [Bell and ordered-moment exponents](../marks/README.md). They vanish together. |
| What if Bob has fewer bits? | With $c$ bits, the best conditional Bell score at success probability $2^{-c}$ bounds every interactive protocol from above. A single reply attains at least a fraction $1-1/e$ of that bound. Theorem 9 gives the exact decay exponent of the optimal Bell score for every fixed worst-case budget per target ebit. Expected budgets allow a different limiting score below the reliable cost. |
| Can one fix the error diagram? | Theorem 10 recovers $\xi$ from one spin-zero projector at each even length. Theorem 13 recovers the entire feedback curve from growing marginals of those projectors. |

## What remains open

At total Pauli error probability $q=4873/20000$, the four Bell probabilities are $(1-q,q/3,q/3,q/3)$. The [assisted-capacity result of Iyer and collaborators](https://arxiv.org/abs/2612.21041v1) and the [criterion of Yan and Gan](https://hexagonmath.org/2612.06437v1) give

$$
Q(D_q)=0\quad\Longleftrightarrow\quad\beta(J_{D_q})>0 .
$$

The numerical estimates are **upper bounds**. The Bell input on one use gives $\beta<0.32302832$. Using the [angular bound in the companion study](../marks/README.md) gives $\beta<0.300812$. The existence of any positive lower bound remains open. Without the assistance hypothesis even zero cost can coexist with zero unassisted capacity, as the erasure example in Section 5 shows.

At $n=60000j$ the projector uses the four row lengths $j(45381,4873,4873,4873)$. Theorem 13 allows the first $\lfloor\sqrt n\rfloor$ physical pairs to be tested. The diagrams still grow without bound. The proof compares these marginals with a mixture in which every pair shares one unknown rotation. Independently rotating each pair would erase correlations used by the test.

## Reproduce the finite checks

From this directory, with Python 3.11 or later and assertions enabled, run

```sh
python3 -I -B exact.py
python3.13 -B numerical.py
```

The first script uses the standard library. It bounds the single-use entropy crossing by rational logarithm and exponential series. It checks the filtering example and a 10,000-copy case, the first-success and erasure probabilities, finite convex optimization against its dual, the free-spin weights through 66 sites and the repeated-quartet counts at $n=60000$, $k=244$. It checks both marked scores in Figure 1 and all three bars in Figure 2. The conversion of the quoted angular bound is checked separately from its [derivation](../marks/exact.py).

The second script requires NumPy. We tested it with Python 3.13 and NumPy 2.5.2. It checks a three-message adaptive tree and combines its 15 paths into one test by repeating each label bit 101 times. It also checks all 256 phase choices in a small compression, 24 weighted entropy identities and six complex Schmidt filters. It builds a six-site projector directly and computes two-pair reductions including collisions. A missing transpose, omitted projection factor, incorrect prefix accounting and independent rotation model are among the negative controls. These are finite tests of the formulas. The limiting arguments and capacity implications are mathematical proofs and cited results.

## Rebuild the paper

Use pdfLaTeX with the standard AMS, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark packages. Figures and references are embedded. From this directory run

```sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
```

The file is `build/main.pdf`. Check the third log for unresolved references and layout warnings. The reference build used TeX Live 2026.

[Capacity study](../paper/capacity.pdf) · [Spin-zero construction](../paper/partitions.tex) · [Related results](../PRIOR.md)
