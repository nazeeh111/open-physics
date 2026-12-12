# Two copies of the quantum cloning game

**Status on 12 December 2026. Partial progress.** The exact unrestricted value remains open. Let $\tau$ be the largest real root of $t^3-14t^2+47t-26$. The certified interval is

```math
\frac{\tau}{16}\;\le\;\omega_2\;\le\;
\frac{1438267792472806888417546931}{2500000000000000000000000000}.
```

The endpoints are $0.57481515620563046789\ldots$ and $0.5753071169891227553670187724$. The remaining width is $0.00049196078349228748\ldots$. The new upper certificate removes 9.60% of the width between the cubic lower bound and Patel's upper bound.

## Papers and results

- **[Gram matrices of accepted vectors in the two-copy quantum cloning game](paper/accepted.pdf)** proves the unrestricted upper bound. Starting a word at a vector accepted by a specified Bell test gives exact reductions at both ends of a matrix element. The final proof uses an integer sum of squares and a rational bound on all remaining coefficients. [LaTeX](paper/accepted.tex) · [Source archive](paper/arxiv/accepted.tar.gz) · [Certificate](certificate/README.md)
- **[Bell-test compatibility in the two-copy quantum cloning game](paper/compatibility.pdf)** proves that the optimum is exactly $\tau/16$ if, for each player and each coordinate, that player's two pulled-back single Bell projections for that coordinate commute. Coupling between the outputs is allowed. One private qubit per player suffices. With trivial private registers the compatible optimum is exactly $(5+\sqrt{17})/16$. A quantitative estimate applies to arbitrary responses. [LaTeX](paper/compatibility.tex) · [Source archive](paper/arxiv/compatibility.tar.gz) · [Lean coverage](lean/README.md)

## The unrestricted question

The referee and the two players share any state on two referee qubits and two finite player systems. The referee draws a uniform pair of bits independently of this state. Each player sees the whole pair and uses a local channel to return two qubits, with no communication. On coordinate $j$ the referee tests $R_j$ with Alice's output for a zero and Bob's for a one. Both projections onto $(|00\rangle+|11\rangle)/\sqrt{2}$ must pass. There is no restriction on the initial referee marginal.

The missing step is to match the upper bound and an achievable score without the four commutations. Equation (14) of the compatibility paper is an equivalent operator inequality for proving the cubic value. Section 8 bounds a possible improvement by a defect measured on four vectors. There is no argument here forcing that defect to vanish. The [route log](ROUTES.md) gives a checkable obstruction to extending one part of the proof.

## Reproduction

Run in this directory with Python 3.10 or later. The first three commands use the standard library. The last one is an optional second implementation using Clang++.

```sh
python3 -IB checks/strategies.py
python3 -IB certificate/verify.py certificate/accepted.json.gz
python3 -IB checks/hermite.py
python3 -IB checks/direct.py
```

The [strategy check](checks/strategies.py) reconstructs the two original characteristic polynomials, Patel's three-class quotient, the modified compatible gate, and the two-qubit strategy with no private register. It uses both rational arithmetic and an intentionally inverted gate as a negative control. The [certificate notes](certificate/README.md) specify the two independent calculations. [Lean instructions and coverage](lean/README.md) explain what is checked in the kernel.

Use `python3 paper/build.py compatibility accepted` to extract the archived sources and build them in isolation with pdfLaTeX. Add `--match` for byte comparison on the same TeX distribution. Each archive has a single top-level source with its own references. The external certificate and checker are distributed separately here.

## Sources and credit

[Colisson Palais, Escolà-Farràs and Speelman](https://doi.org/10.4230/LIPIcs.TQC.2025.2) introduced the game. [Naig and Fenner](https://arxiv.org/abs/2608.00930v1) proved the original two-copy interval. [Chucheng Xiang](https://doi.org/10.5281/zenodo.25004547) identified the cubic strategy and its commuting tests. [Ronak Patel](https://github.com/ronak14p/two-copy-quantum-cloning-bound/tree/36b65a8decb1df7f700eb9398b5e58298096cb21) obtained the same score with permutations, the three-class quotient and a stronger upper certificate. The modification here changes two unused addresses in Patel's gate. [Prior results and replay details](PRIOR.md) distinguish these contributions.

Nazeeh Abdul-Hadi selected the unrestricted problem and specified the scope and proof checks. OpenAI Codex developed the new arguments, carried out the computations, wrote the manuscripts and implemented the checks. Separate Codex reviews examined the operator estimates, the witness and the certificate algebra. These are research preprints.

[Research plan and target statement](../../RESEARCH_PLAN.md#p17) · [QIQCOP record](https://qiqc-op.com/problem/op_f92f25883c32f923/)
