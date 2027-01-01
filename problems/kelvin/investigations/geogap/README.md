# Finite excision and the periodic Kelvin comparison

[The manuscript](excision.pdf) proves a test for the capped limiting minimizers of [the volume penalty paper](../profile/profile.tex). It counts each interface once. A radial transport removes a prescribed region, preserves every surviving volume and changes the volume of the period by the amount removed.

- Theorem 1.1 gives an exterior wall test for a partial chamber with a Lipschitz radial graph.
- Theorem 1.2 compares the measured response to that of a uniform isotropic distribution of walls. Corollary 1.4 gives an explicit upper bound on a possible periodic gap from these tests.
- Theorem 4.1 gives a version for balls using wall areas and pressures without wall normals.
- Section 5 gives two measures which pass second-variation checks and fail finite excision. Neither measure is an actual partition.

The geometry of all possible minimizing chambers remains uncontrolled. These results leave the equality of the unrestricted and periodic infima open.

## Checks

Run the following commands in this directory with Python 3.10 or newer and pdfLaTeX.

~~~sh
python3 -B check.py
pdflatex -halt-on-error -no-shell-escape excision.tex
pdflatex -halt-on-error -no-shell-escape excision.tex
~~~

The standard-library checker verifies rational bounds for the numerical constants, the 14-face body-centered cubic example and the polynomial identities in the spherical modes. It also checks 5,145 rational transport matrices. The [recorded output](results.txt) accompanies the proof.
