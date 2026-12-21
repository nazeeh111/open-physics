# Pauli checks for approximate qutrit encodings on seven qubits

[Paper](proximity.pdf) · [LaTeX](proximity.tex) · [Source with certificates](arxiv/proximity.tar.gz) · [Verification](checks/run.py) · [Independent calculation](crosscheck/compare.py) · [Lean coverage](../lean/README.md) · [Open problem](../README.md)

**Partial result.** Any exact code must put, on average, **less than $61/62$** of its mass in each stabilizer subspace of dimension at most 32. This holds after arbitrary single-qubit changes of basis. It gives no general reason for the mass to concentrate in any such subspace. The existence of an unrestricted $((7,3,3))_2$ code remains open.

## Error and probability

Let $V$ be any complex $128$ by $3$ isometry. In a chosen frame of Pauli axes let $\varepsilon$ be the largest Frobenius norm of the traceless part of $V^*EV$, divided by $\sqrt3$, over all 210 weight-one and weight-two tests. For a specified outcome projector $\Pi$, let $\delta=1-\operatorname{tr}(V^*\Pi V)/3$ be the probability of missing it on the maximally mixed input. The paper proves $m\delta+n\varepsilon>1$.

| Outcome projector in this frame | $m$ | $n$ |
| --- | ---: | ---: |
| Either sign of one weight-one check | 4 | 11 |
| Either sign of one weight-two check | 17 | 52 |
| Either sign of one weight-three check | 5 | 16 |
| Either sign of one weight-four check | 26 | 30 |
| Any joint outcome of two independent commuting checks | 62 | 77 |

A common bound for the first four rows is $26\delta+52\varepsilon>1$. An isometry entirely in the joint eigenspace in the last row must have $\varepsilon>1/77$. If the axes for the tests and checks differ, use $3\varepsilon$ in these inequalities. The statements allow nonzero scalar means and all ranks of the error Gram matrix.

The proof projects the isometry onto each outcome. A projection can lose rank. After normalization its identity compression need not be scalar. The key estimate uses the same weighted list of errors, including the identity, on both sides of the projection. A lower bound on the compression errors inside the target sector and an upper bound outside it give a bound on how much the errors can cancel.

## Relation to earlier work

[Qingyun Qian](https://github.com/OpenRSI-Foundation/physics-commons/issues/2017) treated three and four independent checks. [Xinglang Zhang and Zhiqing Cui](https://github.com/DelicateNorman/pc-90147/blob/05738f3c6eea2d1b48f97259fc76fbf3945377ae/proof.md) gave estimates for two checks under exact detection, with seven exceptions. We use their subgroup argument in cases 3 and 5. The [earlier manuscript in this project](../paper/qutrit.pdf) excluded exact containment for all two-check types. The new inequalities control approximate detection and partial containment simultaneously.

In the order $(r,x,y,z,t)$ used by Zhang and Cui, the exceptions $(2,0,2,3,0)$, $(2,1,1,2,1)$ and $(2,1,1,3,0)$ contain a weight-four product. The remaining four are $(2,1,2,2,0)$, $(4,0,1,2,0)$, $(4,1,1,1,0)$ and $(4,0,1,1,1)$. They are cases 0, 1, 2 and 4 in the paper, where $t$ is written first and $r$ last.

## Reproduction

From this directory, use Python 3.11 or newer with the standard library.

```sh
python3 -I -B checks/run.py
python3 -I -B checks/negative.py
python3 -I -B checks/bundle.py --replay
```

The first command enumerates the long check patterns and proves the six integer bounds. For a single calculation append one of `small`, `parity4`, `pair0`, `pair1`, `pair2`, `pair4`. The second command checks 50 altered inputs and boundary cases. The third needs pdfLaTeX and checks all 20 archive members, builds the extracted manuscript in isolation and runs the same proof inside the archive. Add `--match` to require matching PDF bytes with the same TeX installation. In an already extracted source archive run `python3 -I -B anc/run.py`.

| Certificate | Lower coefficients | Upper coefficients | Lower bound | Upper bound |
| --- | ---: | ---: | ---: | ---: |
| Global $A_2$ estimate | 56 | — | $0.000215$ | — |
| Four-site parity | 302 | 24 | $0.001172$ | $0.699$ |
| Case 0 | 877 | 46 | $0.000169$ | $0.614$ |
| Case 1 | 872 | 45 | $0.002030$ | $0.818$ |
| Case 2 | 334 | 23 | $0.000567$ | $0.601$ |
| Case 4 | 439 | 28 | $0.000177$ | $0.632$ |

The lower and upper bounds are strict. The global row bounds the constant in equation (4.2) and includes a separate $A_2$ term. The other rows bound the weighted defect. Cases 3 and 5 use sixteen commuting characters with rank-two spectral projectors, giving $d\ge1/32$ and $u\le2$.

The optional second implementation is in the repository. It uses Python's standard library and, for the paired lower forms, Clang with C++17, signed 128-bit integers and overflow trapping.

```sh
python3 -I -B crosscheck/compare.py
python3 -I -B crosscheck/compare.py --primary
```

The default command independently expands physical tensor words, computes the quotient forms by collecting Gram matrices before applying the character transforms and evaluates the upper expressions on all physical labels. The second command uses the paper's verifier. Each compares the full integer vectors to the same [recorded digests](crosscheck/rows.json) and checks rational bounds. The physical lower rows are sorted lines of a digit word, one space and its coefficient. The other vectors have one integer per line in class order. All lines end with a newline. The digests detect differences between calculations. The mathematical proof uses the actual integer sums.

Both implementations agreed on all 2,880 lower coefficients and 166 upper coefficients. Omitting the spin signs changes 12, 44, 43, 20 and 25 entries of the five upper vectors in table order. The [formal proofs](../lean/Q733/ProximityBounds.lean) use the numerical energy estimates as hypotheses. Derivations of the positive matrices and the certificate interpretation are in the paper.

The source archive compiled to a 13-page PDF. All pages were inspected.

| File | SHA-256 |
| --- | --- |
| [Source archive](arxiv/proximity.tar.gz) | `b65b95068da869a9bdeecb46d7fe546408c8339d09bc9c14f304e0ae761ea25f` |
| [PDF](proximity.pdf) | `5ac088470d2f552fab09a77b4c15e5c12b80e683b140364257497c6c7c057a2f` |
