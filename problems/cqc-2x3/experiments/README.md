# Searches and tests of candidate arguments

## Factor search

Run from this directory with Python 3, NumPy and SciPy.

```sh
python3 search.py
python3 search.py --seed 310317 --trials 250 --maxiter 300 --output rerun.json
python3 -I -B derivative.py
```

The first command checks the controls and a directional derivative. The second reproduces the search design of [search250.json](search250.json). The third is a standalone rational check for a separate argument. See [the limitations](../ROUTES.md).

The convention for the **gap** is quantum mutual information minus the classical sum in bits. A negative value would be the direction of a violation.

The search uses $W W^*/\operatorname{Tr}(W W^*)$ for a complex factor with six rows. Each of the five column counts, 2 through 6, gets 50 trials. The rank is at most the number of columns. The optimizer runs on real and imaginary parts. It penalizes shortfalls from random information targets to discourage convergence to the zero-information axes. Its objective uses logarithm floors for numerical stability. The final diagnostics independently use squared singular values of the normalized factor and its two tensor reshapes. They sum only positive weights in the Shannon formula.

The bases are computational and Fourier on each side. Section 9 of the paper explains why these suffice in dimensions two and three. The code checks normalization, overlaps and the resulting state and tables numerically. Exact treatment of singular states in the article uses support restrictions or limits, with $0\log 0=0$.

The [captured run](output.txt) recorded no target with a final gap below $-10^{-10}$ bit. The tiny negative values near zero are within floating point error. The cutoff determines when to export a factor for independent checking. It is not a certified bound. Only 60 of 250 runs reported optimizer success, and some runs reached the 300-iteration cap. Search trajectories can vary across platforms.

The controls include a product, a mixture of two mixed products, a missing column, the rank-four example from Section 7 and a small-correlation path. A separate qubit with a **four-dimensional** second party gives a negative gap of approximately $-0.02336234$ bit. The exact bracket for that construction is verified in [excess.py](../checks/anc/excess.py). No numerical search is used to deduce a theorem.
