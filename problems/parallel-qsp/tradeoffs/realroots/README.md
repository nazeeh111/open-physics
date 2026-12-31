# Sharp balanced factorization on an interval for polynomials with real zeros

[Read the article](realroots.pdf) or [download the source and checks](arxiv/realroots.tar.gz).

## Result

Let a degree-$n$ polynomial have only real zeros, with arbitrary locations and multiplicities. The zeros may be split into two groups of sizes differing by at most one so that the product of the two factor norms is at most $n^{1/2+o(1)}$ times the norm of the product. The norm is the maximum modulus on $[-1,1]$. A two-location example with one exterior zero gives the matching lower power.

One split works simultaneously for every compact subset of $[-1,1]+i[-1,1]$ whose real projection is $[-1,1]$. The article also covers any fixed vertical bound. It deduces the same upper power for a common absolute imaginary part, a common confocal ellipse, and the quadratic condition in Corollary 1.2. Repeated bisection gives the corresponding estimate at widths that are powers of two.

The proof is analytic and asymptotic. The estimates do not give a practical onset degree or an optimizer for a supplied list. The sharp power for arbitrary complex zeros is outside this result.

## Reading the argument

- Section 2 separates a signed logarithm estimate from the geometry of the probes. Each probe records the vertical lift needed to reach a fixed multiple of the full norm. Section 3 verifies the inputs for real zeros.
- Sections 4–8 establish the local estimate. An ordering of adjacent pairs protects one direction of the logarithm. Where a gap separates two groups of low probes, moving an even number of signs across the gap can improve the same direction on both outer sides.
- Sections 9–11 order the remaining counts by distance to each endpoint. The resulting logarithmic allowance and the local weighted count add to at most one copy of $\log n$. The loss in the product of the two norms uses half of that sum.
- Section 12 gives explicit examples and finite checks. The appendix proves the signed selection estimate used in the construction.

## Reproduce the checks

Use Python 3.12 with the standard library. Run from this directory or from `anc/` in the extracted source archive.

```sh
python3 -BSO software/check.py
python3 -BSO software/examples.py
```

[The integer checks](software/check.py) exercise 6,092 radial assignments, 64,000 rational contact updates and 9,364 rational quadratic identities. They also verify the integer moment bound on 1,500 triples and use floating point for 9,000 evaluations of the associated logarithmic inequality.

[The polynomial examples](software/examples.py) reproduce the exterior-root family, the geometric example in Table 1, pressure calculations and the low-probe chord comparison. The example of degree 626,349,396 is kept as a list of locations with multiplicities. Real complementary gaps are searched by bisection of the log derivative. Arithmetic for these diagnostics is floating point, including a fourteen-decimal representation of the pulled-back roots. Minor differences in the last digits are possible across systems. The initial-pair column uses a finite sample of probes and a fixed penalty. The transfer column uses the explicit counts in Section 12. These checks do not validate every step of the proof or find an optimal partition.

## Build

Run pdfLaTeX three times on `realroots.tex` without shell escape. Figures are native TikZ. The source archive contains the article and its ancillary checks. The archive is prepared locally and does not indicate submission.

In the checkout, `python3 -BSO build.py --write` builds the archive, verifies its members, and compares clean builds with and without ancillary files. Use `python3 -BSO build.py --match` on the same TeX distribution for a byte-for-byte check.
