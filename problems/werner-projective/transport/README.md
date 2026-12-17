# Positive transport of spherical sign tests

This directory accompanies the bound $v_c<0.692318152$, or $K_{\mathrm G}(3)>1.44442262$, for the real order-three Grothendieck constant. The construction leaves $173/250$ inside the open interval. The finite matrix is a separate comparison at $0.69232$.

## Run

The new calculations run offline with the Python 3.11 or later standard library. Keep assertions enabled.

```sh
python3 verify.py
python3 cells.py 0 599999
```

The first command checks the four data digests, the two original integer arrays, all multipliers, the two matrix inequalities and ring masses twice, the angular inequalities twice, the finite vector bound twice and the scalar implications. The second command evaluates one entry of the matrix of order 600000 and the two unit vectors. Indices run from 0 to 599999. For example, the entry at $(0,599999)$ is 43730498496 at scale $10^{24}$. The full matrix has 360 billion entries. The check uses cell integrals and covers all assignments without writing this array.

A successful run prints the same rounded Gram digest in both calculations on the supplied inputs. Each calculation checks bounds on its own arithmetic. The digest is a comparison of their intermediate results.

```text
37b80f8bb698c5cad7774ef4463296dff9062a66a69d3dc115bdb2fddfe8a6e2
```

## What is verified

- `bounds.py` and `transfer.py` use normalized harmonic recurrences, fixed-point intervals, a direct cosine sum and integer Schur complements.
- `identities.py` and `crosscheck.py` use a polynomial quotient identity for the two filters, exact endpoint signs, differentiated binomial coefficients, an interval Fourier transform and positive diagonal dominance of a Gram residual.
- `axes.py` and `potential.py` recalculate the angular bounds by cosine and Legendre expansions. The angle distribution is unchanged from [Spherical sign tests and the two-qubit Werner threshold](https://github.com/nazeeh111/open-physics/tree/6d49b4f38b2cfb17320d77af5b2d70b618c3fc10/problems/werner-projective), Section 10. Use that paper for the detailed angular remainder estimates.
- `cells.py` with `geometry.py` uses interval integration. `rings.py` independently evaluates the coordinate score using cosine expansions and integer arithmetic. Both include the possible entry rounding cost $600000^2/10^{24}$ in the ratio.
- `verify.py` checks how the new multipliers, transfer error, prior search thresholds, rotation bound and angular estimate combine.

## Data

- `matrix.json` holds the 142 positive weights at scale $10^{12}$, then the header and rows of `rows142.txt` from [Sebastian Pokutta's dyadic rotation archive](https://github.com/ZIB-IOL/lemmata/blob/b44b8f3a5aba458a114655fc99d8528e7c15720c/docs/grothendieck-lower-bounds/certificate-k3-dyadic/verification.zip). The weight array comes from `weights.txt` in that archive. The two original data streams, including the line breaks, are recovered from the JSON and matched by SHA-256. The header lists 35 positive heights, 142 rows and ten higher multipliers at scale $10^{15}$. Each subsequent row has a height index, a rational phase triple and 253 integer harmonic coordinates at the same scale.
- `roots.json` gives the lower endpoints in units of $10^{-70}$ for the largest roots of $P_{406}$ and $P_{4086}$ and then for the 208 positive roots of $P_{416}$ in descending order. Each upper endpoint is one unit above its lower endpoint.
- Each of the 4096 rows of `plan.json` consists of a longitude parameter at scale $10^{15}$, a starting height index and one to three probabilities for consecutive heights at scale $10^{15}$. Heights are indexed from north to south. The other hemisphere uses reflection. The plan may cross the equator.
- `axes.json` is the integer vector specifying the degree-1024 density on rotation axes from the earlier paper.

## Cited dependencies

Section 2 of the paper states the exact inputs from [Pokutta's dyadic proof](https://lemmata.iol.berlin/grothendieck-lower-bounds/dyadic-rotations/). They include the small first moment estimate, meridian row identities, coarse comparison and exhaustion of the cyclic and dyadic searches. The code here checks the new implications from those results. It does not repeat the earlier exhaustive searches. Their independent archive has SHA-256 `fefcddee164a2cbc33b49fa2b649d53f0a2943a6caf0543445da9a1749c8b292` and its own `REPLAY.md`. The separate local model at $0.691985193865$ is independent of the dyadic work.
