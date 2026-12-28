# How much mutual information can two complementary measurements miss?

[Illustrated paper](../paper/fiber.pdf) · [LaTeX](../paper/fiber.tex) · [Source and verification programs](../paper/arxiv/fiber.tar.gz) · [Lean dependency report](fiber-axioms.txt)

## The same two tables can come from very different states

Give Alice a qubit and Bob a qutrit. Both make rank-one projective measurements. The two local bases on each side are mutually unbiased. Each setting gives six probabilities. Write $G$ for the quantum mutual information minus the sum of the classical mutual informations of these two tables, in bits.

If every probability in both tables is within $0.0001$ of $1/6$, fix the two tables and choose any rank from two to six. **Every gap from 0.0002 to 1.96 bits occurs at that rank**, including both endpoints. The same two tables also admit a separable realization of every mixed-state rank.

For the uniform tables a product state has no mutual information and one entangled pure state has about 1.965334 bits. Every mixture of those two states gives the same twelve probabilities. The plot on page 1 follows the gap along this segment. The endpoint states have rank one and the open segment has rank two. Page 4 explains how to prescribe the higher ranks, and page 11 gives an example with both qubit readouts biased.

The [main complementary correlations inequality](../paper/cover.pdf) concerns the sign of the gap for arbitrary data. This paper concerns the range of the gap at fixed data. Its interval construction is independent of the large rectangle calculation.

## What Lean proves

| Module | Scope |
|---|---|
| [QuadraticLift](CQC/QuadraticLift.lean) | A contraction produces a solution of a quadratic measurement equation. The real norm bounds and a right inverse of the derivative are explicit hypotheses. Both choices of constants on page 5 are checked. |
| [FiberContinuity](CQC/FiberContinuity.lean) | Spectral entropy varies continuously along a continuous Hermitian family. The proof projects a closed set of diagonalizations along a compact factor. It allows repeated eigenvalues and changes of rank. |
| [FiberRank](CQC/FiberRank.lean) | For two density matrices $M,N$, every interior mixture is a density matrix of rank $\operatorname{rank}(M+N)$. Each common Born table stays fixed. |
| [FiberSegment](CQC/FiberSegment.lean) | If two complex density matrices have the same two tables and strictly bracket a specified gap, an interior mixture realizes that exact gap with the prescribed tables and rank $\operatorname{rank}(M+N)$. |

In the namespace `CQC.Lift`, [`attain`](CQC/FiberSegment.lean) is the general intermediate value theorem. The corollary `closed_interval` uses the two numerical thresholds in the paper. It requires endpoint states satisfying the stated strict inequalities. These deductions work even if the settings are not mutually unbiased.

The manuscript supplies those endpoints. The finite Fourier calculations and entropy enclosures have exact arithmetic checks. The construction of the endpoints for every table, their separability or entanglement, and the full statement of Theorem 1 remain outside the formalization. The Lean proofs do not use the output of any Python calculation.

## Reproduction

Use the Lean project in this directory with its pinned Lean and mathlib versions. The independent import checks 21 declaration reports. The only logical dependencies in the report are standard Lean axioms.

~~~sh
lake build CQC.QuadraticLift CQC.FiberSegment
report=$(mktemp)
lake env lean -DwarningAsError=true FiberAudit.lean > "$report"
cmp fiber-axioms.txt "$report"
~~~

For a clean build of the paper, extract the [source bundle](../paper/arxiv/fiber.tar.gz) into an empty directory. From that directory run

~~~sh
python3 -IB anc/verify.py
python3 -IB anc/diagnostics.py
pdflatex -no-shell-escape -halt-on-error fiber.tex
pdflatex -no-shell-escape -halt-on-error fiber.tex
pdflatex -no-shell-escape -halt-on-error fiber.tex
~~~

The first program uses Python 3.10 or later with its standard library. It checks the exact Fourier calculations, all three figures, the contraction radii, the entropy bounds and the zero-mass endpoints. The second requires NumPy. It uses explicit local matrices to test 2,304 states, 40 separable mixtures and 160 intermediate gaps. It also checks the ranks of 28 phase derivatives and two singular controls. These numerical tests are separate from the existence proof.

The 48 starting rays are known from earlier work on cyclic roots and mutually unbiased bases, as cited on pages 3, 7 and 13. Nazeeh Abdul-Hadi directed the research. OpenAI Codex developed the arguments, figures, formal proofs and reproducibility checks and prepared the manuscript.
