# Reproducing the lattice investigation

Run from this directory. Use a writable copy for discovery runs. Their
output filenames must be new. Python commands require assertions enabled.

## Exact checks

The two Python proofs need only the standard library. The branch calculation
needs a C++17 compiler with signed 128-bit integers. The last command
cross-checks the saved numerical diagrams against the six point enclosures
from the new interval calculation. By itself it only checks records.

```sh
python3 -B spacing.py
python3 -B forty.py
c++ -std=c++17 -O3 branch.cpp -o branch-test
./branch-test > new-branch.txt
python3 -B check.py --branch new-branch.txt
```

Expected results are in [spacing.txt](spacing.txt), [forty.txt](forty.txt)
and [branch.txt](branch.txt). The reference interval run also enabled
`-fsanitize=undefined -fno-sanitize-recover=undefined`. Each branch covers
8,192 intervals and includes point evaluations at zero and both limiting
angles. The integer endpoints decide the checks. Decimal box printouts
are diagnostics.

## Numerical checks

Use the [project dependencies](../../requirements.txt). Reconstructing
the films from their saved points requires no search library.

```sh
export PYTHONPATH="$PWD/../../src"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 NUMEXPR_NUM_THREADS=1
python3 -B check.py --films
```

The [replay](replay.txt) recomputes equal-volume diagrams, incidences
and both degrees of film relaxation. It checks the recorded rejection
for the reciprocal pattern. Successful runs record a second area integration
with order 11, the volume discrepancies and a floating-point lower estimate
from Bernstein coefficients of each oriented cone determinant. The cone
determinant is the position relative to the cell site dotted with the cross
product of the two surface derivatives. These checks use floating point.

## Discovery runs

```sh
c++ -std=c++17 -O3 -shared -fPIC poly.cpp -o poly.so
python3 -B -c 'import cubic; cubic.numerical_checks()'
python3 -B audit.py
python3 -B screen.py new-cubic.jsonl P4332 I4332 P213 Pa3 Pm3n P4232 I23 P23 P432 --fixed --high 44 --starts 6
python3 -B relax.py cubic.jsonl new-films.jsonl A15 Pa3-2_2_3-149 C15 BCC
python3 -B rotate.py new-rotate.jsonl --samples 24
python3 -B pair_trials.py new-pairs.jsonl new-pair-films.jsonl
```

The [cubic screen](screen.py) generated 3,635 orbit combinations with
6 to 44 sites. It used a short-range repulsion to select 1,564 starts.
Of these, 801 went through the flat-area optimization stage. A cutoff
and a filter on rounded area and nearest distance retained 63 records,
plus three controls. These counts describe [one run](search.log).
The filter can merge distinct structures, and the starts only sample
continuous parameters. The orbit labels abbreviate generators in
[cubic.py](cubic.py). The [saved inputs](cubic.jsonl) keep the actual
parameters, since new optimizer runs can change the order and labels.

[poly.cpp](poly.cpp) clips the weighted cells and differentiates areas
and volumes by moving their supporting planes. The search eliminates
weight derivatives with the equal-volume Jacobian. The
[gradient test](gradients.txt) compares directional derivatives with
central differences and checks the three controls against the project
power diagrams. The [separate audit](audit.txt) recomputes every saved
cubic cell with SciPy's halfspace intersection and convex hull, checks the
rational 40-site weights against the project solver and rebuilds the saved
rotation diagrams.

The [rotation screen](rotate.py) tried 96 starts with either an eight-site
base or a doubled period. These include removal, splitting and reorientation
of sites. [Its ledger](rotate.jsonl) keeps selected starts after optimization.
The [specified pair tests](pairs.jsonl) separately cover both uniform signs,
an alternating sign and the rational reciprocal pattern of the spacing proof.
