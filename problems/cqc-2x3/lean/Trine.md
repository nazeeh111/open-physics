# Complementary correlations in three orthogonal pairs

[Illustrated paper](../paper/trine.pdf) · [LaTeX](../paper/trine.tex) · [Source with both verification scripts](../paper/arxiv/trine.tar.gz) · [Lean dependency report](trine-axioms.txt)

## What the result says

The two experiments use separate copies of the same state. Bob measures in two mutually unbiased qutrit bases. Alice may choose either qubit basis independently of the other. Write $G$ for quantum mutual information minus the sum of the two classical mutual informations, in bits.

Choose a qubit basis $\alpha,\beta$ and label Bob's first basis by $0,1,2$. Pair $|\alpha,j\rangle$ with $|\beta,\pi(j)\rangle$, where $\pi$ is either three-cycle. The result applies to every density matrix whose entries between different pairs vanish. Each pair can contain an arbitrary positive semidefinite block, including a pure block or a block of weight zero. Figure 2 shows the allowed matrix entries.

Let $s$ be twice the sum of the absolute values of the three upper off-diagonal entries in those pairs. Set $f(t)=1-h_2((1+t)/2)$, where $h_2$ is binary entropy. The bound is

$$
 G \ge \frac{2}{3}\bigl(f(s)-f(s/2)\bigr)\ge \frac{s^2}{4\ln 2}.
$$

For the first bound the paper gives equality examples at every $s$ from zero to one. At every interior value, full-rank entangled states can attain it. A single pair gives the aligned example in the [six-page guide](../paper/reader.pdf). The paper also proves a stronger weighted bound, a sharp limit on binary measurements of three equally spaced qubit states, and a one-variable formula for the rank-one optimization. The worked example on pages 9 and 10 has two biased qubit measurements, four zero eigenvalues and one empty outcome column.

## What Lean proves

Start with [the matrix hypothesis](CQC/TrineStructure.lean) and [the final physical theorem](CQC/TrinePhysical.lean). In the namespace `CQC.Trine`, `Displays M F π D` includes positivity, trace one, a fixed-point-free permutation and an equality for every entry of the complex matrix in frame `F`. Frame `F` uses Bob's first basis. Its qubit basis is free. The two measurement frames are `Q` and `R`. The assumptions on their second components say that Bob uses the specified first basis and an unbiased second basis.

| Result | Mathematical content |
|---|---|
| [`Displays.quantitative`](CQC/TrinePhysical.lean) | All three lower bounds in equations (8) and (9), including the nonnegative loss from the first measurement. |
| [`Displays.sign`](CQC/TrinePhysical.lean) | The inequality for the measured Born tables and the spectral entropies of the actual state and its two partial traces. |
| [`Displays.matrix_gap` and `Displays.strict`](CQC/TrineCoherence.lean) | The bound in terms of the three matrix elements, its quadratic consequence and strictness at nonzero coherence. |
| [`Signal.bit_bound`](CQC/TrineChannel.lean) | A binary projective readout of a normalized trine gives at most half its Holevo information minus the quartic correction. |
| [`Tilt.strict_gap`](CQC/TiltTable.lean) | From the two displayed tables and three spectra, the mixed example has gap strictly between $0.08680$ and $0.08681$ bits. The [integer comparison](CQC/TiltRatio.lean) avoids rounded logarithms. |

The [block entropy proof](CQC/TrineAtom.lean) and [dephasing identity](CQC/TrineCost.lean) include zero and repeated eigenvalues. The [basis calculation](CQC/TrineBasis.lean), [measurement direction](CQC/TrineDirection.lean), [change of basis](CQC/TrineChange.lean), [sum over pairs](CQC/TrineReindex.lean) and [conditional tables](CQC/TrineExperiment.lean) derive the three-state experiment. The [mixture proof](CQC/TrineMix.lean) permits zero weights. The [assembly](CQC/TrineAggregate.lean) combines these results. Its two input identities are both supplied in `TrinePhysical`.

The scalar proof uses [projection](CQC/TrineProjection.lean), [entropy integrals](CQC/TrineEnergy.lean), [the cubic identity](CQC/TrinePolynomial.lean), [a quantitative convexity estimate](CQC/TrineCurvature.lean), [the trine bound](CQC/TrineBound.lean) and [convexity of the gap](CQC/TrineJensen.lean). Internal scalar comparisons use natural logarithms. The physical statements use bits.

The extension to more general measurements, the full classification of equality, the extremizing ranks and the pure-state optimization are proved in the paper. The accompanying exact Python script verifies the numerical example's state, bases, partial traces and both tables. Its plot checks use rational logarithm enclosures.

For arbitrary states outside this matrix family, the [main paper](../paper/cover.pdf) uses a separate computer-assisted proof. The [unrestricted Lean theorem](PhysicalReplay.md) still has the [finite table premise](Table.md). The theorems here do not require that premise.

## Reproduce the result

Use Lean and mathlib 4.19.0 as pinned in this directory. To compile the final theorem and all its imports, run

```sh
lake build CQC.TrineCoherence
```

For a separate check of each source and its dependency report, run the following command in the same directory after the build.

```sh
lake env python3 -IB trine_check.py
```

The report covers 98 declarations in 21 files. It accepts the standard Lean dependencies `propext`, `Classical.choice` and `Quot.sound`. The proofs add no axioms and use no admissions or native-evaluation shortcut.

For the paper, unpack the source bundle in an empty directory. The first command needs only the Python 3.10+ standard library. The second uses NumPy for independent numerical tests. Three TeX passes resolve the cross-references.

```sh
python3 -IB anc/verify.py
python3 -IB anc/diagnostics.py
pdflatex -no-shell-escape -halt-on-error trine.tex
pdflatex -no-shell-escape -halt-on-error trine.tex
pdflatex -no-shell-escape -halt-on-error trine.tex
```

Nazeeh Abdul-Hadi directed the research. OpenAI Codex developed the proof, formalization, figures and checks. Two coordinated sessions maintained the shared physical definitions and the earlier illustrative example.
