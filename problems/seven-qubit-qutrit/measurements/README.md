# What the measurement outcomes have in common

[Eight-page paper](measurements.pdf) · [LaTeX](measurements.tex) · [Source bundle with checks](arxiv/measurements.tar.gz) · [Verification commands](checks/README.md) · [Where the investigation stops](../HANDOFF.md)

Suppose seven qubits can protect three logical states. Encode an equally weighted mixture of an orthonormal logical basis. Measure seven independent commuting Pauli operators. Each outcome is a string of seven signs. The measurement can be entangled, and arbitrary rotations of the individual qubits are allowed. The code can be any complex subspace.

## Reading the result

A Pauli test flips a fixed subset of signs, in the measurement coordinates after undoing any rotations. Call the resulting nonzero binary difference **tested**. Add binary strings by exclusive OR. These two pairs have the same difference.

~~~text
0000000  ←—— 0000001 ——→  0000001
0000110  ←—— 0000001 ——→  0000111
~~~

If all four outcomes have positive probability and this difference is tested, all four count towards the first bound.

- **At least half the probability** lies on outcomes belonging to such repeated pairs.
- **More than 1/120 escapes** every set of at most twelve outcomes that contains no two pairs with the same tested difference. In particular this applies to any binary Sidon set, where no difference repeats at all.
- **Four distinct outcomes** sum to zero with each probability at least $1/15360$. The argument does not identify a tested difference among those four.

These are probabilities for the normalized projector onto the code. A bound for a particular input state would be a different assertion.

## How the proof works

[Page 2](measurements.pdf#page=2) shows why a difference occurring only once is restrictive. Only two rows can contribute to that compression. A scalar matrix of size three and rank at most two must vanish. This forces the two rows to be proportional.

[Page 3](measurements.pdf#page=3) turns the measurement into a graph. The computation covers all 2,097,152 labelled graphs. The code is never assumed to be a graph code. [Page 4](measurements.pdf#page=4) uses three-row determinants to bound the omitted probability even when the other rows are small. [Pages 5–7](measurements.pdf#page=5) treat separate bits and a possible Bell pair.

[Page 7](measurements.pdf#page=7) gives the limit. A random orthonormal three-frame has positive probability of satisfying both bounds in **every** such basis while failing error correction. This is a proof using volumes and dimensions. No sampling estimate is involved.

## Verify and rebuild

From the seven-qubit project directory run

~~~sh
python3 -IB measurements/checks/run.py
python3 -IB rebuild.py measurements --match --audit
~~~

The first command runs both graph checks and the exact inequalities. The second compiles and runs the tests from the extracted archive. Use it alone for a full replay. Omit `--match` if the TeX environment differs. From the source archive, run pdfLaTeX on `measurements.tex` three times and use the first command inside `anc`.
