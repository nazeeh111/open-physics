# Resumable complex-column search

This experiment searches the unrestricted space of three independent complex columns. Its lowest measured defect is positive. It provides a diagnostic, with no bound on the infimum over all subspaces.

Use a 64-bit Unix system, a C++17 compiler (Clang or GCC), Python, NumPy and SciPy. The saved run used Python 3.13.2, NumPy 2.5.5 and SciPy 1.18.1. From this directory, choose a private output directory for the compiled scoring library and temporary checkpoints.

```sh
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -IB explore.py --out ./scratch
python3 -IB explore.py --out ./scratch $(seq 0 23)
python3 -IB inspect_trace.py
```

The first command with `explore.py` runs the controls. The second also runs the 24 trials. A single trial such as `--out ./scratch 9` can be run separately. Repeat the command with the same options and software to resume. A stage is saved only after dense tensor products and independently computed reduced density matrices reproduce its scores. A checkpoint records the iteration cap, input digest, versions, trial, predecessor digest, columns, objective, gradient norm and individual compression data. The program verifies the chain and recomputes each loaded score before skipping the optimization. A small residual stops the run for exact analysis. No floating-point tolerance accepts a code.

## Objective and starts

For a full-rank matrix X, let U be the inverse of X†X, and let P = X U X†. For each low-weight Hermitian Pauli E the program evaluates

$$
    R_E=U X^\dagger E X,\qquad
    d_E=\operatorname{tr}[(R_E-\operatorname{tr}(R_E) I/3)^2],\qquad
    F=\sum_E d_E.
$$

Here the expression is the trace of a square. After orthonormalization it is the squared Frobenius norm of the nonscalar part. The search convention uses the full squared norm, three times the individual defect in the paper. Bit zero is the leftmost printed site.

The weights in the table are targets for the sums of squared expectations of P/3. They sample both the pure face and the interior allowed by the linear identity in the paper. They are heuristic choices.

| Trial IDs | A₁ | A₂ | A₃ | Smallest final F |
| --- | ---: | ---: | ---: | ---: |
| 0–3 | 0 | 0 | 0.07 | 1.10424062 |
| 4–7 | 0 | 0 | 0.20 | 1.16230491 |
| 8–11 | 0 | 0 | 1/3 | 1.10424062 |
| 12–15 | 0.010 | 0.12 | 0.19 | 1.23565611 |
| 16–19 | 0.025 | 0.45 | 0.10 | 1.10424062 |
| 20–23 | 0.095 | 0.12 | 0.075 | 1.22294330 |

For each target the four starts are complex perturbations of the two sign tables and two complex Gaussian matrices. The random seed is 4765000 plus the trial ID. If the target is t, the penalty is

$$
25(A_1-t_1)^2+(A_2-t_2)^2+9(A_3-t_3)^2,
$$

with A₁ + A₂ added for a pure target. The four L-BFGS stages multiply the penalty by 25, 8, 1, 0 respectively. The first stage also multiplies single-site defects by eight. Each stage permits 1,200 iterations. The last stage uses F alone. The scoring code uses a Walsh transform for the Pauli coefficients. The independent controls compare tensor-product scores, all weight sums, 12 finite-difference derivatives, a distance-three Steane encoder, and both exact single-test failures.

## Saved observations

[observations.json](observations.json) records all 96 stage summaries and the best final columns as pairs of real numbers. The 96 local checkpoints replayed with identical values and no repeated optimization. Near-equal minima can change order across numerical libraries. [inspect_trace.py](inspect_trace.py) uses the standard library to re-evaluate all 210 tests on the included matrix, including the largest failed test `IYIXIII` in the saved basis. Its total squared defect is about 1.1042406163. The other 95 records include hashes and diagnostic values only.

For exact inputs with Gaussian-integer numerators, use [candidate.py](../checks/candidate.py). The numerical code and its optimizer are independent of the exact proof checkers.
