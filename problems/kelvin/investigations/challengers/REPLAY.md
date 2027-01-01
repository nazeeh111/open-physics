# Checking the crossing experiment

Run from this directory with Python 3.11 or newer and assertions enabled.
Use a writable copy with new output paths for regeneration. Existing trial
inputs are sufficient for the checks.

## Exact calculations

These commands use only the standard library.

```sh
python3 -B guard.py
python3 -B selfcheck.py
python3 -B second.py
python3 -B certify.py S.json.gz ST.json.gz cross-1-1.json.gz cross-3-3.json.gz > new-certificates.txt
python3 -B account.py new-certificates.txt
python3 -B certify.py SSST.json.gz > new-additional.txt
python3 -B matched.py new-certificates.txt new-additional.txt
```

The [verifier](certify.py) reads the integer charts and recomputes the
volume corrections and area enclosures. The [comparison](account.py)
reads its output. The self-check includes a cube, a nonzero volume
transfer with an independently known area and four damaged inputs.
See the [certificate argument](certificate.md) for the mathematical steps.

The [second calculation](second.py) uses the four original integer
charts. It builds ordinary coordinate polynomials, verifies the quadrature
on all 325 monomials through degree 24 and bounds a sixth-order binomial
remainder. It also checks the nine types of oriented chamber boundaries.
Compare the [recorded values](second.txt) with the original intervals.
The [regression](guard.py) alters one integer midpoint in the parallel
control and checks rejection with and without Python optimization.

## Numerical replay

These commands use NumPy and SciPy from the [project requirements](../../requirements.txt).
The period vectors are rows. A saved numerical mesh contains the sites,
periods, ordered wall labels with the second cell's lattice offset, the
number of triangular patches per wall and six Lagrange values per patch.

```sh
export PYTHONPATH="$PWD/../../src"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1
python3 -B audit.py controls.jsonl additional.jsonl crossings.jsonl
python3 -B compare.py
```

[The audit](audit.py) reconstructs each power diagram by halfspace
intersections and convex hulls. It checks the face labels including
periodic offsets, then integrates the saved surfaces in independent
triangle coordinates with order 11. It never calls the project solver.
[The comparison](compare.py) uses the original
[parallel control ledger](../../results/stacks.jsonl) for strip widths
where a new calculation would duplicate a previous test.

## Regenerate the search

In a fresh working copy choose an empty directory for new numerical
outputs. The solver writes a mesh alongside its ledger for each successful
quadratic run. The largest cases can take appreciably longer than the rest.

```sh
mkdir trial
python3 -B controls.py trial/controls.jsonl
python3 -B controls.py trial/additional.jsonl SSST
python3 -B solve.py trial/crossings.jsonl 1,1 1,2 2,2 1,3 2,3 3,3
python3 -B export.py trial/cross-1-1.npz trial/cross-1-1.json.gz
python3 -B certify.py trial/cross-1-1.json.gz
python3 -B perturb.py trial/masks.jsonl
python3 -B twist.py trial/twists.jsonl
python3 -B classify.py trial/profiles.jsonl trial/masks.jsonl trial/twists.jsonl
```

The numerical starts and solvers can vary with floating-point libraries.
The exact calculation uses the included integer inputs. When changing a
start, run the integer checks on the resulting rounded input before
claiming an area enclosure.
