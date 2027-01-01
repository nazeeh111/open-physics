# Gaussian clocks for arbitrary partitions

[Paper](gaussian.pdf) · [Source](gaussian.tex) · [The cost of the exterior](outside.pdf) · [Source](outside.tex)

Sample a random point near a chosen center with a Gaussian density. Its chamber label has a probability distribution. A Gaussian multi-bubble inequality and a comparison with a race of exponential clocks give a perimeter estimate from those probabilities. Integrating over **all** centers recovers ordinary perimeter. A concavity argument then lets us compare each chamber to a ball of the same volume.

A finite window has an exterior. Keeping it as one extra chamber allows unbounded and disconnected regions, without choosing a lattice or controlling cell diameters. Its cost per unit volume vanishes for growing cubes. For an isolated cluster it gives a [separate exclusion](outside.pdf) through volume 19,683 when each cell has volume at most one and the exterior boundary is counted twice.

As dimension grows the ratio between the optimal full area and that of a ball tends to $\sqrt{2}$. This includes the periodic question in [Novaga and Song, v1, Conjecture 15](https://arxiv.org/pdf/2611.34898v1#page=20). Their [second version](https://arxiv.org/pdf/2611.34898v2#page=20) mentions related work underway. Its Question 15 has a different lattice constraint.

## Three dimensions

Run from the project root with Python 3.11 or newer and assertions enabled.

```sh
python3 -B investigations/gaussian/clock.py
python3 -B investigations/checkclock/verify.py
python3 -B investigations/offsets/check.py
python3 -B investigations/offsets/residual.py
```

The [integer midpoint calculation](clock.txt) gives a lower bound above **5.091119455964**. The [independent integral check](../checkclock/README.md) uses a nearby scale and a different quadrature. Both check the numerical inequality after the geometric reduction. The [dominant chamber and residual mass refinements](../offsets/README.md) lift the result above **5.111225676158**.
