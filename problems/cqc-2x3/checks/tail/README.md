# Checking the joint spectral bound

[Paper](../../paper/tail.pdf) · [Source archive](../../paper/arxiv/tail.tar.gz) · [Partial Lean proof](../../lean/Tail.md)

## Replay

Run these commands from this directory with Python 3.10 or later. A C++17 compiler with signed 128-bit integers and trapping signed overflow is required. The default executable is `c++`. Set `CXX` to another compiler path if needed. The Python code uses only the standard library.

~~~sh
python3 -IB replay.py
python3 -IB bundle.py --replay --build
~~~

The second command repeats the check in a temporary directory from the source archive, then runs pdfLaTeX three times. Add `--compare` to require a byte match with the PDF in this repository. This requires matching TeX and font versions. With no options `bundle.py` compares names and bytes in the package. The archive itself contains `tail.tex` and an `anc` directory. From its extracted root, use `python3 -IB anc/replay.py`.

## What is checked

- [nodes.py](nodes.py) bounds binary entropy by rational intervals including the endpoint value. It checks 315 intervals for the affine bounds and the three covers in Lemma 3.2. The accepted box counts in order are 19,992, 10,756 and 2,366. The additional shift for a zero probability is used only in the second cover.
- [spectral.cpp](spectral.cpp) verifies Lemma 3.1. It constructs the signed Hermitian matrices over $\mathbb Z[i\sqrt 3]$ after scaling by 30,000. Characteristic polynomials and translated sign counts bound ordered eigenvalues including ties. Integer upper and lower bounds for powers of two complete the test. There are 274,615 initial matrices and 41,744 subdivisions, hence 358,103 tested matrices including parents. Each failed parent must pass through both children. The last row uses the compression for a zero joint cell.
- [examples.py](examples.py) checks Section 5 by integer interval arithmetic, including positivity, normalization, eigenvalues, measurement probabilities and entropy bounds. It encloses the twelve values in the table in units of $10^{-10}$ bit. Zeros in the joint spectrum contribute exactly zero.
- [replay.py](replay.py) checks the five input digests in [inputs.sha256](inputs.sha256), assembles the inputs, compiles with `-ftrapv`, checks the return codes and matches all 14 row reports. A successful run ends with `All exact checks passed.`
- [audit.py](audit.py) independently reconstructs matrices from projections and uses leading principal minors, pivot inertia and a Taylor series for the exponential. The default run applies this second method to 1,594 cases. To use it on every matrix, run `python3 -IB replay.py --audit-all`. This takes substantially longer. The exhaustive calculation in C++ runs in either mode.

The article supplies the reductions to these finite tests and the first variation of the optimum. The strict test compares a bound on $S(AB)+M-S(A)$ with $S(B)$. A state below the resulting entropy threshold may still have a positive gap.
