# Single-error spectra and local symmetries of a qutrit in seven qubits

[Paper](axes.pdf) · [LaTeX](axes.tex) · [Source archive with certificates](arxiv/axes.tar.gz) · [Integer calculations](checks/README.md) · [Lean coverage](../lean/README.md#single-error-spectra-and-local-symmetries) · [Open problem](../README.md)

**The existence question remains open.** Assume a three-dimensional complex subspace corrects an error on one unknown qubit. Let $V$ be an isometry onto the subspace, $P=VV^\dagger$ and $\rho=P/3$. Write $r_E=\mathrm{tr}(\rho E)$. All 210 low-weight compressions are assumed scalar. The scalars can be nonzero.

## How close could the error images come to dependence?

With $E_0=I$ and $E_1,\ldots,E_{21}$ the one-qubit Paulis, the matrix formed by adjoining the columns of $E_iV$ has Gram matrix $G\otimes I_3$. Theorem 1.1 proves

$$
G_{ij}=\mathrm{tr}(\rho E_iE_j),\qquad 0.1 I_{22}\prec G\prec 1.87 I_{22}.
$$

The lower endpoint improves the [previous bound](../paper/gram.tex) by a factor of 1,000. This conclusion includes potential rank degeneracy in its hypotheses. The proof keeps the imaginary entries from products on one qubit. A complex extreme eigenvector selects a real axis at each site. Four [three-copy inequalities](moments.tex) control the correlations on these axes. The last step also uses the fact that the sum of seven signs cannot vanish.

Now include all the two-qubit errors. The sum of the 211 image projectors has **at least 124 eigenvalues above $4\cdot 10^{-8}$** by Corollary 2.4. This uses the [five-dimensional test](../extension/support.tex) in the earlier paper and both bounds on $G$. Up to four directions could still be missing.

## Can a local unitary act by the same phase on all codewords?

A transversal gate here is a product of seven one-qubit unitaries preserving the code. If it acts by one common phase on the code and is physically nonscalar, Corollary 4.1 requires

$$
 \sum_{\mathrm{wt}(E)=1,2}r_E^2 > 3\cdot10^{-11}.
$$

In particular such a gate is impossible for a pure code. A product can still preserve the code and act nontrivially on the logical qutrit. An encoder with no nonidentity symmetry is also consistent with these restrictions.

The [earlier classification](../paper/symmetry.tex) and the [six-site](../paper/sixmark.tex) and [seven-site](../paper/axisfour.tex) exclusions leave only a product of five Pauli axes. Align these axes locally. For each of the sixteen allowed binary outcomes, the conditional map to the last two qubits is a scaled isometry. Its range has codimension one for a nonzero outcome. This gives equations on four copies when two copies have the same outcome. The quantitative argument [bounds the contribution of the purity equations](impurity.tex) when the means need not vanish.

## Reproduction

Run from this directory with Python 3.11 or newer. The first command checks both results using only the standard library. The others provide separate checks.

~~~sh
python3 -IB checks/run.py
python3 -IB audit/controls.py
python3 -IB audit/compare.py
python3 -IB audit/restriction.py
python3 -IB audit/direct.py
~~~

The comparison for the axes uses an expansion in tensor components and checks each of the 1,133 coefficients for every inequality. The controls include a complex rank-three projector, an example that needs the odd-sign bound, and a count of the 462 ordered Pauli products used for the 124th eigenvalue. Removing the largest equation contribution separately breaks each of the four numerical estimates.

The parity comparison invokes a C++17 compiler and uses a separate expansion in row and column words. It checks every signed equation against the Python generator and the final signed coefficients against the digest of the primary calculation. The C++ check shares the Python validation of the logical forms. The restriction check uses a Walsh transform across both parities to test the support of the quantitative functional. No search state or floating-point solver is needed.

| Parity calculation | Count |
| --- | ---: |
| Signed coordinates | 23,637 |
| Detection, alternation, complement and purity equations | 21,293 + 21,327 + 385 + 7,474 |
| Positive test vectors | 20,034 |
| Blocks across six logical forms | 1,646 |

Use exactly one of the two distributed input formats. The reader prints the selected file and both digests. The signed output stream consists of one integer numerator and one positive integer weight per line.

| Item | SHA-256 |
| --- | --- |
| Compressed repository input | 2151eb90340b4ada5f846db42b845d02c5285caaf9e73e7721a274ff7286b010 |
| Uncompressed archive input | 1976b200c307d71e7a831743af9e48d251343bc56e986e0bd332a3fd7d17ffe4 |
| Ordered equations | 125cc3bdc5462be998a1e714cc530a55a6d38016cbfc76e5d9c9e92d2468bb9d |
| Signed numerator and weight pairs | 1204b4c45080550773f1cce98a2021a3e3807d08d5bab5076f37ce84a1398030 |

To rebuild the paper from the package in a temporary directory, run the following command with pdfLaTeX. It verifies each member against this directory, compiles three times and checks the log. Add the optional flag `--match` for a byte comparison in the same TeX environment. Add `--replay` and `--direct` to execute the primary checks and the separate parity expansion from the extracted files.

~~~sh
python3 -IB checks/bundle.py
~~~

The literature and earlier work are listed in the [references](references.tex) and [prior work record](../PRIOR.md). The paper credits OpenAI Codex assistance in derivation, computation, checking and writing. The checks establish the necessary conditions in conjunction with the paper proofs. They do not certify an encoder or disprove the existence of arbitrary complex codes.
