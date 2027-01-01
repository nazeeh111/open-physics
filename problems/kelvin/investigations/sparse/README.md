# How much of the Kelvin graph needs to be searched?

[Read the proof](sparse.pdf) · [AMS source](sparse.tex) · [Run the checks](check.py) · [Underlying certificate](../sampling/README.md)

The two-scale certificate uses a grid of $n^{15}$ voxels. Its interval
for the least full perimeter density remains valid after restricting
all three minima to the same smaller family. The argument allows
arbitrary global competitors, including aperiodic partitions and
disconnected cells.

| Quantity | Bound |
| --- | --- |
| Logarithm of the size of the common family before applying the enlarged-volume cap | $\Theta(n^{12})$ |
| Bits needed for the largest separator and its patch data | $O(n^8)$ |
| Search time for additional arithmetic error $\delta$ | $\exp(O(n^8))$ times a polynomial in $n$ and $1/\delta$ |
| Working space | Polynomial in $n$ and $1/\delta$ |
| Time for width $\varepsilon$ using the companion rate | $\exp(O(\varepsilon^{-4}))$ |

The description length grows like the area of the walls measured in
voxel faces. Section 7 shows this order is sharp for the specified
family by switching individual voxels along the faces of unit cubes.
Even the first separator reveals at least $8n^8$ independent choices,
wherever it is placed. These bounds count exact descriptions. The
search can avoid visiting all members of the family.

## Why the lower endpoint survives

Restricting a minimum can raise it. To preserve the lower endpoint,
the proof first minimizes ordinary perimeter with a price for excess
volume on an open cube. A local comparison bounds the number of
mixed boxes at every subdivision depth, for almost every common
sampling offset. Inside a patch, rare names can then be replaced by
one frequent name at no increase in the priced pair cost. The proof
keeps the common sampling law throughout.

## How the search splits

A separator is eight layers of patches wide. Each local interaction
can see at most one of the two remaining child regions. A name
absent from every separator on the path to a split can be given
distinct identities in the two children. For names still present,
the search records how much volume each child contributes. The
enlarged-cap calculation counts each distinct name once per
neighborhood. Section 6 gives the recursion and precision bounds.

The finite intervals and elementary termination argument use the
sampling paper. The faster rate additionally uses the
[volume penalty](../profile/profile.tex),
[positive kernel](../correlations/optimized/minimizers.tex) and
[linear rate](../correlations/optimized/endpoint.tex) results.
The constants in that rate are qualitative. No large graph optimum
or improved numerical bound for Kelvin's problem is reported.

## Reproduce

From this directory, use Python 3.11 or newer with assertions enabled.

```sh
python3 -B check.py
pdflatex -no-shell-escape -halt-on-error sparse.tex
pdflatex -no-shell-escape -halt-on-error sparse.tex
```

The standard-library checks cover the explicit numerical estimates,
three assignments on the actual $32^3$ voxel torus at $n=2$, five
non-dyadic subdivision trees and 6,000 periodic interaction scopes.
A nine-site cycle tests the counting rule against all 21,147
partitions at each of four settings, including both a volume price
and an enlarged cap. The script tests these cases and does not
implement the full high-resolution search.
