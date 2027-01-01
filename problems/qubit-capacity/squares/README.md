# The cost of squares in a quadratic test for quantum channels

Open Physics · Research draft · 1 January 2027

[Paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](check.py) · [Complex matrix checks](vectors.py)

A quadratic test for zero quantum capacity asks about every receiver observable at every block length. A sufficient proof writes its matrix as `L + R^Γ`, where both matrices are positive and `Γ` transposes the observable coefficients. Each matrix accounts for a sum of squared norms. How large do the two sums have to be?

**For qubit input and output, uniformly bounded relative cost is possible exactly for antidegradable channels.** These are the channels whose receiver can be simulated from the environment. In any finite dimension the condition is equivalent to a complete signed lift. One linear map on observables must reproduce the receiver's means in the environment without increasing the variance, including experiments with a retained reference system.

## What is bounded

For a Hermitian basis $B_i$ and channel adjoint $\Phi$, put $F_{ij}=\Phi(B_iB_j)$. The relative cost is the least $K$ such that

$$
\operatorname{Tr}[(L+R)\tau^{\otimes n}]\le K\,(\operatorname{Tr}[F\tau])^n
$$

for every positive single-use test matrix $\tau$ on the coefficient and input registers. The test can correlate those two registers. It repeats independently across uses.

| Condition | Result |
| --- | --- |
| A complete signed lift exists | Relative cost at most two at every length. Two is optimal when the channel has a nonzero Schwarz deficit. |
| No complete signed lift exists | Every certificate for the original test costs exponentially much for large lengths. A fixed finite list of single-use test matrices suffices to detect this. |
| The filtered Tiles qutrit channel of Section 4 | Certificates exist at every length with finite cost. The exponential lower bound applies to all of them. |
| A nonantidegradable Pauli channel with a nonobtuse radial boundary triangle | For large lengths there is no certificate, even without any size restriction. |

The [companion study](../paper/README.md) already gives the unrestricted certificate obstruction on the depolarizing line. This paper relates the cost at arbitrary lengths to a single matrix feasibility problem for general channels. The [readout study](../readout/README.md) treats other variance comparisons, including tests without a retained reference.

**The scope is proof certificates.** Their failure alone supplies no physical input or observable violating the quadratic inequality. At total depolarizing Pauli error probability `4873/20000`, the unassisted capacity question remains open here.

## Reproduce the checks

From this directory, run the following with Python 3.10 or later.

```sh
python3 -I -B check.py
python3.13 -B vectors.py
```

The first script uses the standard library and exact rational arithmetic. It verifies the displayed Pauli data, 168 radial laws including singular endpoints, both signs of the majorant, the qutrit support gap by two methods and the marginal obstruction. It also checks finite polynomial and symmetrized tensor identities.

The second script requires NumPy. It reconstructs signed lifts on two damping channels and tests the quadratic forms directly on complex two-use observables. It also checks a nonunital qubit filter and the full-rank qutrit example at noise parameter `10^-6`, including the rearrangement of matrix indices. These are numerical implementation checks. The proofs of the general statements are in the paper.

## Rebuild the PDF

The source uses pdfLaTeX, AMS classes, Latin Modern, geometry, microtype, booktabs, TikZ, hyperref and bookmark. It includes the figure and bibliography.

```sh
build=$(mktemp -d)
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -file-line-error \
    -interaction=nonstopmode -output-directory="$build" main.tex || exit 1
done
printf '%s\n' "$build/main.pdf"
```

The reference build used TeX Live 2026. Font and package versions can change PDF bytes.
