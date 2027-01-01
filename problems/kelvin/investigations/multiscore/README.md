# A Gaussian race that uses distance

[Proof](quantile.pdf) · [LaTeX](quantile.tex) · [Integer verifier](quantile.py) · [Recorded output](quantile.txt)

The full perimeter density of any partition of three-dimensional
space into unit-volume cells exceeds **5.172**. The estimate holds
even for the lower limiting density. Cells may be disconnected or
unbounded and there is no periodicity assumption.

## How the spatial information enters

Place a Gaussian at a point in the foam. Each label must win a race
of independent clocks with probability equal to its share of the
Gaussian mass. The [Novaga–Song comparison](https://arxiv.org/pdf/2611.34898v2#page=5)
uses a constant rate for each label. A [previous refinement](../offsets/README.md)
changes the rates to account for a label with more than half the mass.

The new race uses the actual fraction of each sphere surrounding
the point occupied by each label. The sphere starts at radius zero
and grows during the race. Its radius at an exponential time has the
same distribution as the distance of a Gaussian sample. This keeps
the winning probabilities correct. The cumulative rates still have
radially decreasing densities, which permits a comparison to balls
at every time.

The calculation mixes the two rates in fixed proportions. It uses
61.5% of the sphere rate and 38.5% of the constant rate. The Gaussian
standard deviation is 32% of the radius of a unit-volume ball.

## Reproduce

With Python 3.11 or newer and assertions enabled, run the following
from this directory.

```sh
python3 -B quantile.py
pdflatex -no-shell-escape -halt-on-error quantile.tex
pdflatex -no-shell-escape -halt-on-error quantile.tex
pdflatex -no-shell-escape -halt-on-error quantile.tex
```

The verifier uses only the standard library. It checks the normal
distribution and logarithm by series, encloses eight radial moments,
then integrates a lower chord over every one of 1,880,064 rectangles.
The fixed rational parameters are enough to verify the bound.
It does not search for minimizing foams.
