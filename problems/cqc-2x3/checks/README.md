# Replaying the proof calculations

For the unrestricted theorem, see the [replay guide for *Complementary quantum correlations on a qubit and a qutrit*](cover/README.md). It explains the complete archive, independently checked parts and remaining formalization work.

For [*Complementary correlations at fixed measurement data on a qubit and a qutrit*](../paper/verification.pdf), see the [figures, exact gap calculation and reproduction commands](preparation/README.md).

For [*A sharp bound for the more biased of two complementary qubit readouts*](../paper/readout.pdf), run the following commands from this directory. The two exact checks require Python 3.10 or newer and only its standard library.

~~~sh
tiles="$PWD/cover/tiles"
out=$(mktemp -d)
tar -xzf ../paper/arxiv/readout.tar.gz -C "$out"
(
  cd "$out"
  python3 -IB anc/verify.py --tiles "$tiles"
  python3 -IB anc/example.py
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode readout.tex
  done
)
~~~

The first program checks both thresholds, all 293 graph coordinates and the squared-radius cutoff against 1,753 original rectangles in 26 archives. The second reconstructs the rank-two example and bounds its information gap by rational intervals. Omitting the `--tiles` option uses the bundled slab endpoints. To reproduce the optional comparisons, run `python3 -IB "$out/anc/samples.py"` with NumPy. That program checks decimal evaluations, the two endpoint constructions and random complex matrices of every rank. The [formal proof guide](../lean/Readout.md) distinguishes the analytic optimum from the global gap reduction.

For [*Sharp information bounds for qubit measurements and a qubit–qutrit application*](../paper/measurement.pdf) the [Lean guide](../lean/POVM.md) gives the exact statements about arbitrary finite qubit measurements. To check the bundled derivations and examples from this directory, run

~~~sh
python3 -IB measurement_panels.py
out=$(mktemp -d)
tar -xzf ../paper/arxiv/measurement.tar.gz -C "$out"
(
  cd "$out"
  python3 -IB anc/algebra.py
  python3 -IB anc/example.py
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode measurement.tex
  done
  python3 -IB anc/diagnostics.py
)
~~~

Only the last diagnostic requires NumPy. The exact programs check a polynomial certificate, the sharp weighted qubit coefficient, spectral enclosures for both entangled examples and the binary detector formula. The numerical experiment compares information and relative entropy for 768 qubit measurements, 528 bipartite states and 384 ensembles with replacement probabilities. The computation is independent of the unrestricted finite cover.

For [*A three-column estimate for complementary quantum correlations*](../paper/columns.pdf), see the [formal coverage and replay](../lean/Columns.md). From this directory run

~~~sh
out=$(mktemp -d)
tar -xzf ../paper/arxiv/columns.tar.gz -C "$out"
(
  cd "$out"
  python3 -IB anc/algebra.py
  python3 -IB anc/verify.py
  python3 -IB anc/diagnostics.py
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode columns.tex
  done
)
python3 -IB columns_costs.py
~~~

The first two Python programs use exact arithmetic. They check the sharp examples, the coefficients, all 130 curve samples in Figure 2 and the ten rounded entries of Table 1. The numerical programs require NumPy. The bundled diagnostic exercises the column argument and 289 singular inputs. The [separate test of the loss bounds](columns_costs.py) integrates in matrix eigenbases on 128 positive definite states, including 16 products. It uses both measurement orders and two further choices of bases for the steps that allow them. At a product state it checks factorization directly, since subtracting entropies can produce a tiny negative value from roundoff. These diagnostics supplement the proof.

This page covers *Complementary correlations at a fixed qubit marginal*. For *Sharp information exclusion for two qutrit bases*, see the [separate archive, certificates and checks](exclusion/README.md).

For *Hellinger distance and an entropy remainder for two qutrit measurements*, see the [two independent integer checks and example](roots/README.md).

For *Complementary correlations with small conditional signals*, see the [sharp matrix certificate, ordered expansion and rank checks](signals/README.md).

For *A bias threshold for qubit–qutrit complementary correlations*, see the [bias and uniform bounds, obstruction and entropy checks](biases/README.md).

For *Complementary correlations near two fair qubit readouts*, see the [qutrit certificate, independent verification and entropy intervals](central/README.md).

For *Mixed moments for qubit–qutrit complementary correlations*, see the [two matrix verifiers, scalar checks and examples](moments/README.md).

For *Complementary correlations from the qutrit marginal*, see the [operator identities, rational comparisons and exact entropy intervals](marginal/README.md).

For *Complementary correlations near one uniform qutrit readout*, see the [variance thresholds, perturbations and examples](balance/README.md).

For *Weighted information inequalities for qubit ensembles and complementary correlations*, see the [eight rational checks and package verifier](hidden/README.md).

For *Complementary correlations for separated qutrit eigenvalues*, see the [polynomial sign, entropy intervals and negative controls](separation/README.md).

For *Complex squares and information loss in two qutrit bases*, see the [two rational Gram matrices, independent verification and entropy checks](square/README.md).

For *Odd trial functions for complementary correlations on a qubit and a qutrit*, see the [15 rational identities, scalar checks, mixed states and reproduction instructions](odd/README.md).

For *A fourth-power trace bound for qubit–qutrit complementary correlations*, see the [three polynomial identities, 5,520 angular cells, independent expansions and mixed examples](rotation/README.md).

For *Mutual information under binary mixing and complementary measurements on a qutrit*, see the [weight and angle certificates, limiting constant and examples](flag/README.md).

For *A joint spectral bound for complementary correlations on a qubit and a qutrit*, see the [matrix and entropy checks](tail/README.md).

For *Complementary correlations near a pure marginal*, see the [rational estimates and five independent projector checks](lift/README.md).

For *Complementary correlations on every qutrit plane*, see the [nine exact covers, scalar bounds and mixed states](twin/README.md).

Run these commands in the directory containing [the main README](../README.md). The default check uses the Python standard library, version 3.10 or newer.

```sh
python3 -I -B checks/paper.py
python3 -E -s -B checks/test_package.py
python3 -I -B checks/paper.py --compile
python3 -I -B checks/paper.py --replay
```

The first command checks the listed SHA-256 hashes, inventory, archive paths, file types and exact bytes. It requires the top-level TeX source and the 33 inputs under `anc/` in the archive. The tests also reject a damaged member, a duplicate, an unexpected path, a symbolic link, a missing source and an edited proof file. The third command compiles the extracted source three times with pdfLaTeX and shell escape disabled. It checks for missing glyphs, unresolved references, LaTeX warnings and overfull boxes. It compares PDF bytes with the included PDF. Byte identity can depend on the fonts and TeX distribution.

The fourth command runs **all 15 proof calculations** inside a temporary copy extracted from [the same archive](../paper/arxiv/complementary.tar.gz). It can take considerable time. The two plane calculations and the commuting-score test are the largest jobs. To use two worker processes where supported and speed up integer matrix elimination with a local C compiler supporting 128-bit integers, run

```sh
python3 -I -B checks/paper.py --replay --accelerate --jobs 2
```

The optional helper is built from the bundled `anc/schur.c`. The Python path is the default. The programs need no network access or external optimizer. To select individual calculations, repeat the `--only` option. For example, to check the new qutrit marginal tests and the example in Section 7, run

```sh
python3 -I -B checks/paper.py --only fair --only bias --only obstruction
```

## Proof inputs

The [article](../paper/complementary.pdf) gives the algebraic reductions. The entries below are the task names. They name the verifier under [anc/](anc/) with the extension `.py` removed. The [evidence directory](evidence/) contains captured output. The proof rests on the checks of identities and inequalities, including the data files, together with the reductions in the article.

| Task | Sections | What the code verifies |
| --- | --- | --- |
| `excess` | 2–5 | Tangents and the strict two-sided bracket for the unrestricted optimum |
| `qutrit` | 5 | Paired affine bounds and the cover giving an excess below 1/200 bit |
| `obstruction` | 7 | Failure of the two direct crossed estimates and positivity of the rotated estimate and true gap |
| `product` | 9 | The Weyl coefficient identity and Hermitian matrix signs for the covariance bound |
| `frame` | 10 | The qutrit compression inequality with a separate Gram certificate |
| `plane` | 10–11 | The angular polynomial bounds on the uniform plane and the additional-outcome inequality |
| `stability` | 12 | Polynomial signs for the three-weight estimate |
| `event` | 15 | The two-event argument with a free qubit reference |
| `pressure/littles`, `pressure/knots` | 19 | Matrix inequalities for the prescribed table |
| `commuting` | 20 | The two determinant tests for a commuting score |
| `planes` | 22 | The six interval certificates for arbitrary states on the exceptional plane |
| `questions` | 23 | Penalized determinant tests after pinching into the plane and its complement |
| `fair` | 24 | Dual metric estimates assuming one uniform qutrit law |
| `bias` | 24 | Dual metric estimate assuming a qutrit outcome of probability at least 7/10 |

The distinct names `plane` and `planes` refer to different results. The first concerns arbitrary two-dimensional supports with uniform eigenweights. The second concerns arbitrary weights on the span of two particular measured rays.

## Verification record

All 15 calculations were run using Python 3.14.7, in separate batches. The [recorded outputs](evidence/) are for comparison on replay. The rational and integer checks establish the finite steps listed above. The reductions to those steps require the proofs in the paper. In particular the calculations do not test a finite sample in place of the full state space.

The extracted archive was compiled with pdfTeX 1.40.29 (TeX Live 2026). The resulting PDF matched the included PDF byte for byte. All 111 rendered pages were visually checked. The two SHA-256 digests are

```text
965a493866f3f6e8ae844eab4a2a05f7012cf13d783b36586b7f12fdf73a9789  paper/arxiv/complementary.tar.gz
944161873f6f00ac425d3113e5430bada5884cb6f87a7daee349534a5572b150  paper/complementary.pdf
```

## Repacking the source

Run `python3 -E -s -B checks/make_source.py new-source.tar.gz` with an unused output path. The command writes a gzip-compressed ustar archive with fixed metadata and rereads every member. All verification inputs are included. To compile manually, extract to a clean directory and run `pdflatex -no-shell-escape -halt-on-error complementary.tex` three times at the archive root. References are typeset directly in the source. No external figures or bibliography processors are needed.

The [Lean library](../lean/README.md) and [exploratory search](../experiments/README.md) have separate coverage and dependencies.
