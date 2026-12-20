# Exact checks for separated qutrit eigenvalues

[Paper](../../paper/separation.pdf) · [LaTeX](../../paper/separation.tex) · [Source bundle](../../paper/arxiv/separation.tar.gz) · [Lean 4 coverage](../../lean/Separation.md)

Run from the problem directory with Python 3.10 or newer. The arithmetic uses the standard library.

```sh
python3 -I -B checks/separation/verify.py --replay
python3 -I -B checks/separation/controls.py
```

The [verifier](verify.py) compares the archive with [three input hashes](inputs.sha256) and the files in the repository. It then runs both extracted programs under `-I -O -B`. The checks use explicit exceptions and work with Python assertions disabled. Add `--build` to run pdfLaTeX three times in a temporary directory. With the same TeX installation as the release, `--compare` also compares the PDF bytes. The bundle contains `separation.tex` and the two scripts below, under `anc/`.

## Polynomial sign

[boxes.py](boxes.py) forms the polynomial in Section 6 from the two measurement orders. The degrees in $(w,e,f,c)$ are bounded by $(18,5,5,3)$. In each coordinate it substitutes $(\alpha+\beta v)/(1+v)$ and clears the denominator. The equivalent homogeneous substitution covers both endpoints. The code checks the sign at **every coefficient** in each array of size $19\cdot6\cdot6\cdot4$. All 38,304 entries across 14 arrays are strictly positive. This proves a sign on closed intervals. No sampling or eigenvalue tolerance enters the certificate.

The script also checks the rational estimates for leakage, the frame eigenvalues, the trace condition and the negative determinants at $w=397/1000$. Those determinants are an obstruction to the proof method. Section 22 of the [first paper](../../paper/complementary.pdf) proves the information inequality on that particular support.

## Two states at the spectral boundary

[examples.py](examples.py) uses exact arithmetic in $\mathbb Z[\omega]$ with integer denominators. It checks the measurement projectors and the two overlaps, the joint and marginal states, and the classical probabilities. Hermiticity and the characteristic coefficients certify positivity and nullity. The two zero eigenvalues at rank four are removed exactly before isolating positive roots. Every zero contributes exactly zero to entropy.

The intervals are open, in bits. Each upper endpoint is one trillionth above the listed lower endpoint. The last column is bounded directly before rounding.

| Joint rank | $I(A:B)$ | $I(X:R)$ | $I(Z:Q)$ | $I(A:B)-I(X:R)-I(Z:Q)$ |
|---:|---:|---:|---:|---:|
| 4 | 0.018292192531 | 0.002358919166 | 0.007381534237 | 0.008551739128 |
| 6 | 0.018292270465 | 0.002362997744 | 0.007381531754 | 0.008547740967 |

[controls.py](controls.py) tests pure states, repeated and exactly dyadic roots, trace, rank, Hermiticity, zero logarithms and rejection of a negative eigenvalue. It changes polynomial signs and degrees, moves a box below the certified threshold and changes an archive input. Each invalid case must be detected.
