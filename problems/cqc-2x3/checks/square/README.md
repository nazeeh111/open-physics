# Checking complex squares and information loss

[Paper](../../paper/square.pdf) · [LaTeX](../../paper/square.tex) · [Source bundle](../../paper/arxiv/square.tar.gz) · [Lean 4 scope](../../lean/Square.md)

From the problem directory run

~~~sh
python3 -IB checks/square/bundle.py
python3 -IB checks/square/bundle.py --replay
python3 -IB checks/square/bundle.py --build
~~~

The first command checks every archive member against the source files here. The second runs the full calculation in an extracted copy. The third builds the extracted TeX with three pdfLaTeX passes. Use `--compare` to check PDF identity on matching TeX and font installations. The archive also runs by itself with `python3 -IB anc/replay.py`. Python 3.10 or later suffices, with no third-party modules.

## Two positive matrices

For a qutrit measurement $M$ write $\mathcal D_M(A)=\sum_i|\operatorname{Tr}(M_i A)|$. With $Q,R$ mutually unbiased, Theorem 2.1 states that

~~~math
a\mathcal D_Q(T^2)+b\mathcal D_R(T^2)
\le \sqrt{a^2+b^2+2ab/3}\operatorname{Tr}(T^*T)
\qquad(\operatorname{Tr}T^2=0).
~~~

The weights are $(1,1),(5,2),(2,5)$, up to common positive rescaling. The last case exchanges the bases. All three constants are attained. No commutation or normality assumption on $T$ is needed.

| Weights | Rational input | Distinct symmetry classes | Size | Rank |
| --- | --- | ---: | ---: | ---: |
| $(1,1)$ | [gram_1_1.json](gram_1_1.json) | 829 | 315 | 297 |
| $(5,2)$ | [gram_5_2.json](gram_5_2.json) | 1,623 | 315 | 297 |

Each JSON array gives the two integer weights, a positive denominator and one integer numerator per orbit, in the order specified in Lemma 2.2. The matrices were found by numerical projection with exact rational recovery. Their verification does not depend on that search.

- [verify.py](verify.py) expands the orbits, tests 388 matrix coefficients of the Laurent identity and checks positive semidefiniteness by integer elimination on sixteen subspaces. It checks every division and zero pivot.
- [independent.py](independent.py) computes all six Jordan matrices directly over the Eisenstein integers. It checks both mixed blocks of the Laurent identity, constructs a change of basis, checks the off-block entries vanish, verifies the inertia by integer elimination and tests eighteen independent kernel columns.
- [replay.py](replay.py) checks the [file hashes](inputs.sha256) and runs both paths. A PSD calculation with a numerical eigenvalue tolerance would be insufficient for the proof.

## States and limitations

[examples.py](examples.py) checks both states of Section 4.1 using rational intervals, square roots bounded with integers and explicit series tails. The parameter $t$ is the mass on the orthogonal line. For the coordinate and Fourier bases the gaps in bits lie in the following open intervals.

| $t$ | Joint rank | Crossed term in nats | Lower bound in bits for $(5,2)$ | Actual gap in bits |
| --- | ---: | ---: | ---: | ---: |
| 0 | 4 | $(-.000420,-.000419)$ | $(.0001215,.0001216)$ | $(.0624153,.0624154)$ |
| $1/50$ | 6 | $(-.000386,-.000385)$ | $(.0002143,.0002144)$ | $(.0661264,.0661265)$ |

The lower bounds hold with either basis fixed and the other replaced by any mutually unbiased basis. Equal weights give a negative estimate in both orientations. [states.py](states.py) reconstructs the density operators over a multiquadratic field, checks their spectra and tables, and independently compares decimal logarithms with the [rational transcript](examples.txt). The two zero eigenvalues at $t=0$ contribute zero.

[control.py](control.py) checks the larger signal $s=4/5$ at rank four. Even the best of the lower bounds is below $-0.002051$ bits while the actual gap is above $0.18378$ bits.

[obstruction.py](obstruction.py) establishes an upper bound below $0.765$ for a two-dimensional entropy loss divided by its column cost. It uses rational inequalities throughout. [limits.py](limits.py) compares the asymptotic formulas with high-precision numerical calculations and exercises a pure state with a missing outcome. The proof of the limits is in Section 5. The sharp ratio $2-\sqrt2$ concerns the intermediate sum over pairs. The optimal constant for the entropy loss in nats lies between $2-\sqrt2$ and $3-\sqrt5$.
