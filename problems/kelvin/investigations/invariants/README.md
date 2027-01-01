# The cost of fitting nearly spherical cells together

[Paper](rearrangement.pdf) · [Source](rearrangement.tex) · [Checked arithmetic](verification.txt) · [Gaussian comparison](../gaussian/README.md)

Consider the probability that two samples taken near a point lie in the same cell. Integrate over all sampling centers. A ball maximizes each cell’s contribution for a fixed volume. Can the entire foam approach the sum of those individual maxima?

**No.** A spherical harmonic calculation bounds the cost of assigning mass to balls in terms of the shortfall in this probability. The best center removes the first harmonic, which represents translation. A Voronoi estimate then shows that the costs cannot all be small. Truncating the cost includes distorted chambers and fragments of small volume.

For the Gaussian scale and scores in the paper this adds more than **0.0002996** to either of two lower bounds. With [the residual mass estimate](../offsets/residual.pdf) it gives **full area density above 5.111525** without periodicity, boundedness or connectedness assumptions.

## Reproduce the arithmetic

From the project root with Python 3.11 or newer and assertions enabled, first verify [the two input scores](../offsets/README.md). Then run

```sh
python3 -B investigations/invariants/packing.py
python3 -B investigations/invariants/radial.py
python3 -B investigations/invariants/curvature.py
```

The combined output should match [verification.txt](verification.txt). The first program checks the angular estimate on 1,000 bins and combines the constants. The second verifies the radial inequalities on 1,391 leaves. The third uses [check.py](../offsets/check.py) to control curvature of the scores.

The comparison uses cubes repeated with distinct labels. A single exterior label would change the perimeter charge and violate a mass constraint in the residual argument.
