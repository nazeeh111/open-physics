# Why four measurement outcomes cannot suffice in a pure code

[Illustrated paper](outcomes.pdf) · [LaTeX](outcomes.tex) · [Source archive with the two checks](arxiv/outcomes.tar.gz) · [Verification instructions](checks/README.md)

Can seven physical qubits protect one logical qutrit against an error on any one qubit? The [general question](../README.md) is open. This paper proves a necessary condition under **purity**. Purity means that on every encoded input, each pair of qubits has the completely mixed state.

> Pick any nonzero encoded state. Measure seven independent commuting Pauli operators, after any separate rotations of the qubits. **At least five distinct strings of signs must have positive probability.**

The measurement basis can be entangled. A familiar two-qubit example measures the product of the two X signs and the product of the two Z signs together. This gives a Bell basis. The theorem allows the corresponding kind of joint measurement on seven qubits.

## What changes when the measurement is entangled?

| Measurement on any one input | Arbitrary code | Pure code |
| --- | ---: | ---: |
| Separate orthonormal basis on each qubit | [At least 11](../support/support.pdf) | [At least 19](../sparse/sparse.pdf) |
| Complete stabilizer basis, with local rotations allowed | [At least 4](../nullity/nullity.pdf) | [At least 5](outcomes.pdf) |

Every count is a lower bound, conditional on a code of dimension at least three. None of these counts says that the minimum can be attained. In particular a pure code whose states have larger supports would be consistent with this result.

## A route through the proof

1. **Which four outcomes could work?** [Figure 1 on page 2](outcomes.pdf#page=2) shows the two possibilities. Read plus and minus as zero and one. If the four bit strings fill a plane over the binary field, five independent checks have certain answers. Earlier work rules this out. The other four-point configuration has just four certain checks.
2. **Can a local rotation remove one outcome?** [Figure 2 on page 7](outcomes.pdf#page=7) shows two rotations that reinforce each other on a selected pair of positions and cancel elsewhere. When the signs permit this, purity lets one entry be rotated to zero.
3. **Can the other two columns exist?** [Pages 8–10](outcomes.pdf#page=8) keep the four complex amplitudes as variables. Each remaining column must solve linear equations. Extra solutions that occur only at special amplitude values get their own cases.
4. **How is independence tested?** [Figure 3 on page 11](outcomes.pdf#page=11) represents a possibly nonzero two-by-two determinant by an edge. Two independent columns need at least one such edge. If an edge survives, every nonzero row has to be independent of one of its endpoints.
5. **Why do the last edges disappear?** [Page 13](outcomes.pdf#page=13) works through one example. Three equations cancel all but one determinant multiplied by a strictly negative factor. This forces that determinant to vanish. [Figure 4 on page 14](outcomes.pdf#page=14) accounts for all 106 cases.

## Reproduction

From this directory, with Python 3.11 or later and a C++17 compiler, run

~~~sh
python3 -IB checks/run.py --audit
~~~

The same command works from the `anc` folder of the extracted archive. To see the worked example in isolation, append `--cases 100`. The [checking guide](checks/README.md) explains the inputs, resumable runs and expected counts. The calculation needs no optimization software or network access.

To compare the archive against the repository sources and compile the extracted LaTeX, run `python3 -IB checks/bundle.py`. Add `--match` to require identical PDF bytes in a matching TeX environment, or `--audit` to repeat the full checks from inside the archive. With only the source archive, run pdfLaTeX on `outcomes.tex` three times.

The two calculations share the classification into cases. They use different rank checks, constructions of the error matrices and polynomial arithmetic. The [Lean 4 results](../lean/README.md#four-outcomes-in-a-pure-code) cover selected algebraic steps. The exhaustive classification and the overall theorem still depend on the mathematical proof and the finite calculation.
