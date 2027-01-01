# Reconstructing qutrit codes in seven-qubit subspaces

[Read the paper](spaces.pdf) · [Test your own columns](checks/README.md) · [Download the source and checks](arxiv/spaces.tar.gz) · [Lean coverage](../lean/README.md#reconstructing-qutrit-codes)

**A failed encoder can still tell us something about every encoder nearby.** Take its three columns and add their spin reversals. Spin reversal means complex conjugation followed by a Pauli Y on each qubit. We can decide exactly whether **any** three-dimensional subspace of this enlarged span corrects an arbitrary error on one qubit. We can also test which solutions already lie in the original span.

The unrestricted [seven-qubit problem](https://qiqc-op.com/problem/op_4765bc6f2ac91d46/) remains open. No proposed code has to lie in one particular small span.

## Two searches that begin the same way

Each input below starts with four vectors in 128 dimensions. After spin reversal each spans eight dimensions. In both cases the identity and pair tests leave 12 independent directions in a space of skew matrices. One step of the calculation keeps a direction only if its second image can be matched by a first image from the current space.

| Example | Dimensions left at successive steps | What the final step proves |
| --- | --- | --- |
| `bridge` | **12 → 8 → 7 → 6**, then 6 again | The six surviving matrices recover a physical six-dimensional space. Two qutrits there pass the 189 pairs. Both fail the same one-qubit test. |
| `falling` | **12 → 8 → 7 → 6** → 5 → 4 → 3 → 2 → 1 → 0 | A solution needs at least four surviving matrices. Already at three, all qutrits in the input space are ruled out. |
| `larger` | 13 → 10, then 10 again | All three trials retain all eight physical dimensions. The calculation gives no verdict. |

[Figure 6](spaces.pdf#page=13) shows where the first two paths separate. [Figure 8](spaces.pdf#page=18) shows the two candidates and the final single-qubit failure. To see both paths yourself, run these two lines from this directory using Python 3.10 or later.

```sh
python3 -IB checks/examples.py bridge | python3 -IB checks/solve.py -
python3 -IB checks/examples.py falling | python3 -IB checks/solve.py -
```

The matrices being counted here are **bivectors**. Their columns live in the physical space. The number of independent bivectors and the dimension spanned by their columns measure different things. For example, `residual` ends with one bivector whose columns and spin partners span four dimensions.

## What the exact test covers

* **Six physical dimensions.** Every three-plane passing the pair tests spans six dimensions together with its spin reversal. In a given spin-invariant six-dimensional space, a point on a sphere specifies all three logical directions at once. The solutions are empty, two opposite points or a great circle. Adding single-site tests preserves this list of possibilities. Restricting back to the original span can also pick out one point.
* **Larger spaces.** Write k for the number of independent bivectors on which the identity and all 189 pairs vanish. The program always decides the specified search when k ≤ 10. The mathematical procedure reaches k ≤ 12 using an additional factorization. The program can settle further examples by taking successive preimages. A stalled search reports `unknown`.
* **Even approximate encoders.** The [six-coordinate example](spaces.pdf#page=17) gives a uniform lower bound greater than 0.796 on the root sum of squared pair errors. Any exact code would place more than 0.193% of the probability outside that span on a maximally mixed input. This statement holds after any independent changes of local basis.

All tests allow complex linear combinations. The input programs accept real and imaginary parts given by exact fractions. No assumption of zero error means, nondegeneracy or codeword-stabilized form enters the search. In the full 128-dimensional space k is 7,938, so the small-k theorem does not decide the original question.

## A reading route

| Pages | Question |
| --- | --- |
| [1](spaces.pdf#page=1) · [2](spaces.pdf#page=2) | What are the 210 equations, and what does one point on the sphere represent? |
| [3](spaces.pdf#page=3) · [4](spaces.pdf#page=4) | Why are the three original directions and their three spin reversals independent? |
| [5](spaces.pdf#page=5) · [6](spaces.pdf#page=6) · [7](spaces.pdf#page=7) | How does a cubic determine 189 scalars? How do five kernels turn the search into linear equations on a sphere? |
| [8](spaces.pdf#page=8) · [9](spaces.pdf#page=9) | How can one find a compulsory smaller space? Why can a third retry matter? |
| [10](spaces.pdf#page=10) · [11](spaces.pdf#page=11) · [12](spaces.pdf#page=12) | How does a degree-four factor reveal a hidden six-dimensional space? |
| [13](spaces.pdf#page=13) · [14](spaces.pdf#page=14) · [15](spaces.pdf#page=15) | How can a short matrix calculation rule out solutions? What do the eight smallest eigenvalues measure? |
| [16](spaces.pdf#page=16) · [17](spaces.pdf#page=17) | How far outside an excluded space must an exact solution go? |
| [18](spaces.pdf#page=18) · [19](spaces.pdf#page=19) · [20](spaces.pdf#page=20) | Which examples can I rerun? Where does the proof stop? Which results does it use? |

## Verify and rebuild

The [input guide](checks/README.md) explains the two JSON layouts, exact chart, stopping rules and quantitative tests. The [solver](checks/solve.py) uses alternating matrices and a Pfaffian. The [independent verifier](audit/verify.py) uses reduced operators, traces of matrix powers and a separate calculation of the surviving directions. The [spectral verifier](audit/gap.py) counts negative eigenvalues by exact elimination.

```sh
python3 -IB checks/controls.py
python3 -IB audit/identities.py
python3 -IB checks/bundle.py --audit
```

The last command checks the archive against the working source, builds [the paper](spaces.tex) in a temporary directory with pdfLaTeX and runs the bundled checks there. Add `--match` to require byte equality in the same TeX environment. The extracted archive itself needs only three runs of `pdflatex -no-shell-escape spaces.tex` to build the paper. Its verification files are under `anc/`. All eight drawings are defined in [the LaTeX source](figures.tex).
