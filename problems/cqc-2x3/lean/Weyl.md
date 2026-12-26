# Qutrit coordinates for the complementary correlations estimate

[WeylCap.lean](CQC/WeylCap.lean) reduces the two matrix tests in [Edge.md](Edge.md) to explicit real polynomial inequalities. The reduction works for **every pair of unbiased complex qutrit frames**. The trace and symmetry statements have no certificate hypotheses. The [endpoint certificates](CapProof.md) prove the two inputs to [physical_cap](CQC/WeylCap.lean).

## Why the coordinates suffice

1. [WeylTrace.lean](CQC/WeylTrace.lean) uses the two clocks with eigenvalues $1,\omega,\overline\omega$. In coordinates of the first frame, the second clock is unitary with zero diagonal. Orthogonality and the column norms force one of two cyclic supports. An orientation $r$ with $r^2=1$ accounts for the choice, including all original phases. No restriction to real states or real bases enters the construction.
2. With $i=(b,a)$ and $j=(d,c)$, the proof gives $W_iW_j=\omega^{2(bc-ad)}W_{i+j}$ and $W_i^*=W_{-i}$. It proves orthogonality and spanning, then computes the product of an arbitrary list of modes and the reversed product. Adding their traces is essential since the Fourier coefficients can be complex. The weight is zero for nonzero total index. At index zero the weight is $2$ for zero phase and $-1$ otherwise. This gives the real trace rule for words of any length, including the empty word.
3. [WeylSymbols.lean](CQC/WeylSymbols.lean) has separate copies of the two constant observable coefficients. Independent changes of the two signs and the nine translations leave all real trace words invariant. Fourier inversion recovers the readouts and proves the nonnegativity of the spectral factor at both endpoints and throughout the interval.
4. [WeylCap.lean](CQC/WeylCap.lean) expands the four terms of $U-V-7(UV+VU)/200$ in both orders. For a physical input with $\operatorname{Tr}(T^2)=1$, each word value equals $2/3$ times the real ordinary trace. The polynomial multiplies the comparison by the value of $TT$. The resulting identity is

$$
P_d(w)=\frac49\bigl(\text{right side of the comparison}-\Gamma(U-V-7(UV+VU)/200)\bigr).
$$

Here the Fourier coefficients represent $T,U,V$ themselves. The [numerical witnesses](../checks/cover/endpoints.py) use scaled variables and the normalized trace as in Section 7 of the [paper](../paper/cover.tex). Those scales must be accounted for when checking their coefficient identities.

## Scope and replay

`CQC.Cover.Weyl.Test d` is a universal inequality for conjugate-symmetric coefficients with the stated eigenvalue interval for the second observable and two homogeneous centering equations. It need not assume a normalization. The tests at $d=0$ and $d=1/20$ suffice for the physical cap estimate. See [the assembly theorem](certificates/CQC/CapProved.lean) for their joint use.

With the pinned Lean 4.19.0 project, run

~~~sh
lake build CQC.WeylCap
lake env lean -DwarningAsError=true WeylAcceptance.lean > weyl-check.txt
cmp weyl-check.txt weyl-axioms.txt
~~~

[WeylAcceptance.lean](WeylAcceptance.lean) checks the constant, inverse, nonzero phase and nonzero index cases, the Fourier readout, a zero observable and the full trace formula. The [axiom audit](weyl-axioms.txt) lists fourteen declarations.

The argument develops Section 7 and Appendix C of the [manuscript](../paper/cover.tex). Nazeeh Abdul-Hadi directed the investigation. Codex developed the signed clock, reversal and polynomial proofs in Lean. The companion formalization supplied the shared qutrit frames, spectral calculus and trial estimates.
