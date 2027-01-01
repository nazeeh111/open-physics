# Sharing noisy qubits under separate measurements

Open Physics · Research draft · 1 January 2027

[Paper](main.pdf) · [LaTeX source](main.tex) · [Exact checks](check.py) · [Matrix tests](vectors.py)

Two receivers choose local measurements. A single linear rule assigns probabilities to every pair of outcomes. We require those probabilities to be nonnegative, but allow the joint matrix to have negative eigenvalues. Each receiver may make a collective measurement on its own qubits.

The answer depends on **when the sender chooses a code**.

## One rule for the entire physical input

Write $D_t(W)=tW+(1-t)\operatorname{Tr}(W)I/2$. The multiplier $t$ is the fraction of each Pauli expectation that survives. The desired marginals on $n$ qubits are $D_a^{\otimes n}$ and $D_b^{\otimes n}$.

| Requirement | Exact region for $0\le a,b\le1$ | Largest equal multiplier |
| --- | --- | --- |
| One use | $a^2+b^2\le1$ | $1/\sqrt2$ |
| Every length, allowing a new rule at each length | $a^2+ab+b^2\le a+b$ | $2/3$ |

The second region coincides with ordinary asymmetric quantum cloning. Outside it, the sum of the two marginal errors approaches at least one exponentially fast, even when measured by average total variation on independent Pauli eigenstates with single-site readout. Randomly sending the whole block to one receiver attains the limiting optimum. The proof uses a separate Bell test on just two sites at each receiver.

At $t=10127/15000$, corresponding to total nonidentity Pauli error $4873/20000$, the finite bound excludes an exact rule from 85 sites onward. This is a sufficient obstruction length. The first actual failure may be earlier.

## A rule chosen for each qubit code

For a channel $N$ from one logical qubit, let $d_\times(N)$ be the smallest worst-case trace distance to a channel that can serve as both marginals of such a rule. Trace distance includes the factor one half and uses no extra reference. Let $F$ be the best overlap with a normalized Bell state after decoding.

Theorem 6 gives
$$
\frac{1-F}{128}\le d_\star-d_\times(N)\le\frac{2(1-F)}{3},
\qquad d_\star=\frac{1-1/\sqrt2}{2}=0.1464466\ldots .
$$

The same bound holds for the error of making the hardest pair of binary measurements jointly measurable on the logical qubit. Proposition 9 gives the exact value for every unital qubit channel. Theorem 10 bounds the error of a common linear rule using just the pairwise measurement error.

By [Goel's binary measurement criterion, Section 4](https://hexagonmath.org/pdf/2612.01781v1), a zero-capacity physical channel has jointly measurable binary pairs on every code. Theorem 10 then bounds the common-rule error by $0.1099333\ldots$ on every qubit code. At positive capacity the supremum over codes is $0.1464466\ldots$.

**The capacity sign at $4873/20000$ remains open.** The averaging that proves the physical-input obstruction moves a general code to other subspaces, where a different joint rule is allowed.

## Reproduce the checks

Run in this directory with Python 3.10 or newer. Only the second script requires NumPy.

```sh
python3 -I -B check.py
python3 -B vectors.py
```

The first script uses exact arithmetic on all 64 local Pauli coordinate tensors, the 24 proper signed axis permutations, all 25 contractions in the two-site Bell test, the obstruction lengths, and the scalar bounds.

The second script evaluates asymmetric cloners, signed assignments, the covariance bound and a decoder from two surviving directions. It uses the actual Pauli error laws on one through four sites, including the target noise. Its negative control takes the tensor square of a valid one-use assignment and obtains a joint value of $-1/64$ for the two Bell tests. The numerical checks test the implementation and conventions. The all-length claims rely on the written proofs.

## Rebuild the paper

Use pdfLaTeX with AMS classes, Latin Modern, microtype, TikZ, geometry, booktabs, hyperref and bookmark. Both figures are drawn in the source. From this directory run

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

The bundled PDF uses TeX Live 2026. Different package versions or fonts may change the bytes.
