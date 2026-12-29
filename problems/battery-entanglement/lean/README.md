# Exact product transfer in Lean 4

[`InitialPower.matching_product_max`](Attainment.lean) proves that among unit product inputs in the battery ground sector, the greatest transfer fraction is

$$
\max_{x,y}\frac{\|\Pi_+ C(x\otimes y)\|^2}{m}
=\frac{m+2\lfloor m/2\rfloor}{m^2}.
$$

Here $m$ is the number of matching edges. The floor counts disjoint pairs of labels. For example, three labels give $5/9$. The Lean statement uses `IsGreatest`, which requires a product input attaining the claimed value and a bound on every admissible input. The proof constructs the input.

## Assumptions and scope

The result uses complex inner-product spaces for the battery, auxiliary and joint system. Both individual spaces are nontrivial. The labels are `Fin m` with $m>0$. The physical matching has $M=2m$ stars and $m\ge2$.

- [`Clifford`](InitialPower.lean) requires Hermitian involutions that anticommute in pairs. This applies separately to the normalized star pairs $R_i$ and auxiliary operators $G_i$.
- [`Matching`](Matching.lean) requires commuting Hermitian involutions $Y_i$. Each anticommutes with $R_i$ and commutes with $R_j$ for $j\ne i$.
- [`Actions`](Matching.lean) specifies a bilinear pure-tensor map preserving tensor inner products. On pure tensors the linear maps $H$ and $C$ act as $\sqrt2\sum_i R_i\otimes I$ and $\sum_i Y_i\otimes G_i$. Their behavior outside the span of pure tensors is irrelevant.
- The ground condition is $Hg=-\sqrt{2m}\,g$. The map `upper` is $(H+\sqrt{2m}\,I)/(2\sqrt{2m})$. The squared norm in the theorem uses that explicit map.

The formalization starts with these relations. It does not construct the underlying graph Pauli matrices, derive the time-dependent peak power, or treat mixed states and entropy bounds. The general [`ground_transfer`](InitialPower.lean) identity holds for an arbitrary joint vector satisfying the ground equation and the stated commutator relation at that vector. The matching proof derives the commutator on pure tensors.

## Proof route

| Source | What Lean checks |
| --- | --- |
| [InitialPower.lean](InitialPower.lean) | The ground transfer identity. Real orthonormality of the Clifford images of a unit vector. Skew symmetry and contractivity of the imaginary part of their Gram matrix. In odd dimension a kernel vector improves the squared Frobenius norm bound by one. |
| [Matching.lean](Matching.lean) | The local operators $B_i=\mathrm iR_iY_i$ satisfy the Clifford relations. The squares of both Hamiltonians and $\mathrm i[H,C]=2\sqrt2\sum_i B_i\otimes G_i$ follow on pure tensors. This gives the upper bound. |
| [Ground.lean](Ground.lean) | The local battery has a nonzero ground vector. Every $B_iB_j$ preserves the ground sector. |
| [Selection.lean](Selection.lean) | Successive projections choose the battery phases on disjoint pairs. If an auxiliary projection vanishes, one auxiliary involution flips its phase while retaining earlier choices. |
| [Paired.lean](Paired.lean) | With opposite phases, off-pair correlations vanish. Counting the pairs gives the exact numerator for even and odd $m$. |
| [Attainment.lean](Attainment.lean) | The construction gives unit product vectors in the ground sector. Combining attainment with the upper bound yields the maximum. |
| [Acceptance.lean](Acceptance.lean) | A downstream import checks the general ground identity, the upper bound, the case $m=3$ and the maximum. It requests an axiom report for each public theorem. |

In the code, `gram` takes the imaginary part of the inner product, the negative of the convention using expectation of $\mathrm iB_i B_j$. Both factors have that sign change, so their product is unchanged.

## Reproduction

The project pins Lean 4.19.0 and the mathlib v4.19.0 dependency graph. In Bash or Zsh, from this directory with elan installed, run

```sh
set -eo pipefail
lake exe cache get
lake build Attainment
lake env lean -DwarningAsError=true Acceptance.lean | tee .lake/build/axioms.txt
python3 -B audit.py .lake/build/axioms.txt
```

The audit checks coverage of the 26 public theorems and permits only Lean's standard `propext`, `Classical.choice` and `Quot.sound` dependencies. A proof admission, a custom axiom or a missing report fails the check.
