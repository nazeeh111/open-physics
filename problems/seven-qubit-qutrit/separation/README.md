# Hamming distance in the support of a seven-qubit codeword

[Paper](separation.pdf) · [LaTeX](separation.tex) · [Source archive and verification programs](arxiv/separation.tar.gz) · [Exact checks](checks/README.md) · [Lean coverage](../lean/README.md#classical-distance-in-a-codeword) · [Problem](../README.md)

A seven-qubit quantum code that corrects an arbitrary single-qubit error has **dimension at most two** if even one nonzero word has the following property. In some tensor product of local orthonormal bases, any two bit strings with nonzero coefficients differ in at least three positions.

The two-dimensional Steane code attains the bound. One of its states has all sixteen strings of the Hamming code in its support. In a hypothetical three-dimensional code, every nonzero word in every product of local orthonormal bases would have two outcomes of positive probability that agree at five or more sites.

The proof permits arbitrary complex phases, unequal probabilities, nonzero Pauli means and singular Gram matrices. It imposes no condition on the supports of the other words. The existence of an unrestricted three-dimensional code remains open.

## Proof

* [At sixteen points](hamming.tex), disjoint one-error balls fill the cube and force the Hamming code. Its characters describe every direction perpendicular to the chosen word in the code. Pair transitions force the two words to have opposite biases on complementary strings. Their one-bit expectations must agree, so the chosen word has equal magnitudes at antipodal points. Bessel's inequality then precludes a plane of perpendicular companions.
* [At smaller sizes](small.tex), the two companions require at least twice the actual rank of the diagonal Gram matrix in available coordinates. Cross equations can eliminate coordinates without knowing the probabilities. One eight-string case needs a separate calculation on two orthogonal logical lines.
* [The enumeration](enumerate.tex) starts with one point and appends all permitted strings. A separate count checks 27,875,295 sets containing zero. Both classifications agree at each of the sixteen sizes. Choosing representatives transports the code along with its distinguished word. The proof assumes no symmetry of either.

The change of scale in homogeneous equations comes from the [earlier support paper](../support/support.pdf). The present proof is independent of its support bound. See the [references](references.tex) for the Steane construction, classical code methods, the error correction criterion and the open question.

## Reproduction

Use Python 3.11 or newer, the standard library and a C++17 compiler with the extensions listed in [the instructions](checks/README.md). The checked build used Apple Clang 21.

```sh
python3 -IB checks/run.py
python3 -IB checks/verify.py
```

The first command constructs and tests all classes through size fifteen and identifies the size-sixteen class. The second uses the supplied list, verifies its completeness without a symmetry reduction in the direct count, and tests the exclusions independently. The two commands can also be run from the source archive, with `anc/checks` in place of `checks`.

In the repository, `python3 -IB checks/bundle.py` compares every archived member to the sources and compiles the extracted LaTeX with pdfLaTeX. Add `--match` to require the same PDF bytes in a matching TeX environment. Add `--replay --audit` to run both mathematical verifiers from that extraction.
