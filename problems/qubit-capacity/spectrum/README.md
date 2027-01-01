# Three entropy rates at order one for spin-zero projectors

[Read the paper](main.pdf) · [Single-file LaTeX](main.tex) · [Rational checks](exact.py) · [Matrix checks](numerical.py) · [Main qubit problem](../README.md)

**Open Physics · Research draft · 1 January 2027**

A projector has equal nonzero eigenvalues. How much entanglement does the projector have when its matrix entries are treated as the amplitudes of a vector? For one family of spin-zero projectors, the answer depends on how the entropy order approaches one.

## Three answers at the same order

The [capacity study](../paper/capacity.pdf) reduces one channel question to projectors on two copies of the total-spin-zero space. Keep the component of the simultaneous site permutations with row lengths

$$
\lambda=j(45381,4873,4873,4873),\qquad n=60000j .
$$

Write $P$ for that projector, $f$ for its rank and $\rho=P/f$. Form the unit vector with entries $P_{ij,kl}/\sqrt f$ and keep indices $i,k$. The reduced state is $\omega=f(\rho^\Gamma)^2$, where $\Gamma$ transposes the right member of the original pair.

Theorem 1 computes $s_\alpha=\lim_n S_\alpha(\omega)/n$, in bits per site. At each fixed length the Rényi entropy varies continuously in its order $\alpha$. Taking the length limit first gives

| Quantity | Bits per site |
| --- | ---: |
| Any fixed order strictly between zero and one | 2 |
| Order one, the von Neumann entropy | 1.699849 |
| Limit from orders just above one | 1.227663 |
| Order two | 1.160094 |
| Infinite order, from the largest eigenvalue | 0.812766 |

Above order one the answer is a minimization over a real interval. At order one Theorem 6 gives a random four-qubit description. One pairs the qubits as $AB$ and $CD$, fixes the four squared Schmidt coefficients, and draws a unitary on the three equal directions. The mean entropy on the crossed pair $AC$ gives the value at one. Figures 1 and 2 show the discontinuity and the two pairings.

The spectral theorem holds more generally for fixed rational $3/4\le p<1$ with $\lambda=(n-3a,a,a,a)$ and $p=1-3a/n$, along even lengths with integral $a$. The numerical tests of the proposed channel use $p=45381/60000$.

## What the spectrum says about a code

Choose an arbitrary rank-$r$ projector $J$ on the left spin-zero space and condition on it. Call the normalized joint state $\rho_J$ and its right marginal $B_J$. The quantity to maximize is the **gain** $\Delta_J=S(B_J)-S(\rho_J)$. The sign of the maximum gain per site at total Pauli error $4873/20000$ remains open.

Theorem 8 constructs a positive $r$-dimensional matrix $Z_J$ directly from $\omega$ and $J$, in equations (24) and (25). Its eigenvalues measure overlaps between environment outputs for individual code directions and the mean output. Their arithmetic mean is the joint purity. Their geometric mean gives the stronger bound

$$
S(\rho_J)\ge -\frac1r\log_2\det Z_J\ge -\log_2\operatorname{Tr}\rho_J^2 .
$$

The difference can be extensive. Theorem 10 constructs projectors with rank $\lfloor 2^{n/10}\rfloor$ at the specified error probability. Their actual gain per site tends to $-0.1$. Replacing the joint entropy by collision entropy gives an upper bound with lower limit at least $+0.1599$ per site. The determinant bound recovers the actual rate. One vector with unusually small output support accounts for the failure of the purity estimate.

| Question | Result |
| --- | --- |
| Can a code select diagrams that are rare in the limiting law? | Yes. Equation (27) retains each exact diagram weight. Equation (30) quantifies the excess required for nonnegative gain at the proposed noise. |
| Can a few exceptional directions alone explain positive gain per site? | Corollary 9 forces a single diagram to pass the overlap bound (34) on every unit vector of a subspace that retains the code's exponential dimension rate. The other factor still contains the full code projector. |
| Which Pauli coefficients must be present? | Theorem 11 forces substantial squared mass in the code projection at some relative weight above $0.03266$ and at most $0.4873$ at sufficiently large lengths. Equation (45) gives the exponent. |
| Is there a bound at the first length? | At $n=60000$, equation (50) puts the joint entropy more than 6123.73 bits above the collision entropy of the receiver under independent noise. This comparison alone does not determine the gain. |

## Reproduce the checks

From this directory, use Python 3.11 or later with assertions enabled. Only the second script needs NumPy. The reference matrix run used Python 3.13 and NumPy 2.5.2.

```sh
python3 -I -B exact.py
python3.13 -B numerical.py
```

The first script uses rational intervals, integer square roots and a logarithm series with a tail bound. It checks the entropy constants, the two-half output exponent, the Pauli-weight exclusion and the finite offset using exact dimensions at 60,000 sites.

The second builds spin spaces from the kernel of a raising operator and finds the diagrams from simultaneous transpositions and the swap. It tests four small representations on four, six and eight sites, including cases outside the fixed proportions used for the limits. It checks complex projections, the adjoint square, determinant and diagram bounds, and a finite two-copy average. Omitting the complex conjugation in equation (27) gives a measurable discrepancy. The script also checks the four-qubit spectra, the phase average, the trace witness at $n=60000$, the exact-weight convolution and all sampled coordinates of the variational curve in Figure 1. It reads the plotted values from `main.tex`. Numerical minimization is cross-checked using the opposite monotonicities of the two terms. The finite calculations do not establish the limiting statements or the capacity sign.

## Rebuild the paper

Use pdfLaTeX with AMS, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. Both figures and the bibliography are embedded. The reference build used TeX Live 2026.

```sh
mkdir -p build
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=build main.tex || exit 1
done
```

Inspect `build/main.pdf` and the final log for unresolved references or layout warnings.

[Spin-zero construction](../paper/partitions.tex) · [Two-half probes](../paper/ranktwo.tex) · [Capacity study](../paper/capacity.pdf) · [Feedback costs](../feedback/README.md)
