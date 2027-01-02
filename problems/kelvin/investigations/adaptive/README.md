# Can changing the Gaussian clocks alone reach 5.20?

[Proof](ceiling.pdf) · [LaTeX](ceiling.tex) · [Integer verifier](ceiling.py) · [Recorded output](ceiling.txt)

**No, under the two ball constraints below.** The score stays below
**5.19681** at every positive Gaussian scale. This is an upper limit
on one method of proving lower bounds. It says nothing about how low
an actual foam can go.

## What the proof covers

The Gaussian comparison selects one of several independent normal
coordinates with prescribed winning probabilities. Section 2 proves
an exact variational formula for the best expected score. It even
allows allocations that decrease as time passes.

The [spatial clock calculation](../multiscore/quantile.tex) and
[Gaussian layer allocation](../transportclock/transport.tex) then
replace a single chamber by a ball. On that ball, write $h(t,y)$
for the allocation at time $t$ and center $y$, using volume units
in which the ball has volume one. Two identities survive.

1. At each time, the integral over all centers is $t$.
2. At each center, the average over an exponential time of mean one
   equals the mass the sampling Gaussian gives the ball.

The upper test retains just these identities and nonnegativity.
It permits arbitrary angular dependence and imposes no upper bound
on individual allocations. It also covers convex combinations of
such scores at different scales.

## What can still improve

A lower bound of 5.20 based on this comparison needs a gain greater
than 0.00319 outside the score, even if the enlarged allocation
problem could be solved exactly. The proof leaves open a different
sampling law, a joint comparison of several cells or a geometric
correction for a partition's inability to fit all of its cells to
balls simultaneously. In particular, the
[radial change of measure](../transportclock/radialmap.tex)
uses a different sampling law.

## Reproduce

From this directory run Python 3.11 or newer with assertions enabled.
The only dependency is the standard library.

```sh
python3 -B ceiling.py
pdflatex -no-shell-escape -halt-on-error ceiling.tex
pdflatex -no-shell-escape -halt-on-error ceiling.tex
pdflatex -no-shell-escape -halt-on-error ceiling.tex
```

The calculation checks the small-scale derivative bound and 404
intervals in 21 bands. An analytic entropy estimate covers the
remaining large scales. The worst band was $256/864$ to $256/825$
in units of the unit-volume ball radius. The computation encloses
the whole interval, including scales between the tested endpoints.
