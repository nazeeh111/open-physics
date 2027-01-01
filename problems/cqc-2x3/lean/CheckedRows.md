# From qubit purity to an entropy bound

The [599-row theorem](Radial.md) and the [734-row theorem](Reach.md) give stronger purity thresholds. This page records the earlier published selection and its reproduction commands.

The [illustrated paper](../paper/rows.pdf) gives a test that can be applied before either measurement is chosen. Write $\rho_A$ for the two-dimensional reduced density matrix. If

$$
\operatorname{tr}(\rho_A^2)\le \frac12+
  \left(\frac{22641509}{10^8}\right)^2
  =0.5512637929797081,
$$

the two measured mutual informations sum to at most the quantum mutual information, for **every** allowed pair of local bases. The conclusion allows mixed states, repeated eigenvalues, zero eigenvalues and empty outcome columns. The [Lean theorem](certificates/CQC/JoinedPurity.lean) uses the squared overlaps $1/2$ and $1/3$, positivity, unit trace and this purity bound. It requires no numerical certificate from the reader.

## How the argument works

Score Alice’s two possible outcomes by $+1$ and $-1$. Write $x\le z$ for the magnitudes of the resulting biases, in increasing order. These are two perpendicular components of the Bloch vector, up to signs. Thus

$$
x^2+z^2\le 2\operatorname{tr}(\rho_A^2)-1.
$$

The purity condition implies $x\le0.22641509$ and $z\le0.4$. When $z\le0.2$, the analytic square theorem applies. Above that square a [closed cover](certificates/CQC/ReachLocation.lean) locates a verified rectangle. All its edges are included. A state that misses this test can still satisfy the inequality.

| Step | What Lean checks |
| --- | --- |
| [Bias and purity](certificates/CQC/LightPurity.lean) | The unused Bloch coordinate can only increase purity. |
| [Geometry](certificates/CQC/ReachGeometry.lean) | Joins of adjacent rectangles cover six bands. |
| [Two checks per row](certificates/CQC/ArchiveTable.lean) | A matrix inequality and a scalar bound on a disk hold at the same address. |
| [Entropy](certificates/CQC/RestoredApplication.lean) | The checked rows give a gap bound and the equality cases at all ranks. |
| [Final implication](certificates/CQC/JoinedPurity.lean) | The list used by the geometry agrees with the one proved numerically. |

The [80-row theorem](certificates/CQC/SectorResult.lean) strengthens the conclusion on $0\le x\le4/25$, $1/4\le z\le1/2$. The gap in bits is at least $I_QI_R/6{,}400{,}000{,}000$, where $I_Q,I_R$ are the two classical mutual informations. The rank-two entangled example on page 6 has both terms positive and a gap strictly between 0.231257734543 and 0.231257734544 bits. [Exact arithmetic](certificates/rows_example.py) verifies the spectra, outcome tables and logarithm bounds. The zero eigenvalues contribute zero.

## What was proved together

This is a fixed, reproducible result. The [327-row proof](https://github.com/nazeeh111/open-physics/actions/runs/53086465131) joins 321 U rows, three B rows and three T rows. It includes the [earlier 21](Combined.md). The [77 comparison proofs](https://github.com/nazeeh111/open-physics/actions/runs/53092263210) and the [integrated application](https://github.com/nazeeh111/open-physics/actions/runs/53112064691) connect this list to the physical statement. The integration check compared 209 source digests and 442 declaration reports. Only the usual Lean foundations of propositional extensionality, choice and quotient soundness occur in the reports.

For this list, the unrestricted [table theorem](Table.md) still needs both numerical decisions at each of the 1,426 other addresses. That number describes the formal calculation. It gives no probability that the inequality holds and no measure of the set of quantum states. The unrestricted [computer-assisted proof](../paper/cover.pdf) uses independent integer checks and awaits external peer review.

## Reproduction

The small checks need only Python 3.11 or newer. From the Lean directory run

~~~sh
python3 -IB certificates/sector.py
python3 -IB certificates/rows_example.py
python3 -IB certificates/sector_archive.py --emit /tmp/cqc-327-sources
~~~

Use a new destination. The last command extracts the exact 1,789 proof modules and the two joins from the [source archive](certificates/sector-327.json.gz). This checks source documents and reports. To verify the Lean proofs themselves, use Lean 4.19.0 and the locked Mathlib dependencies. From the same directory prepare a fresh project and build the final theorem.

~~~sh
out="$(mktemp -d)/proof"
python3 -IB certificates/sector_project.py --prepare "$out"
cd "$out"
lake exe cache get
LEAN_NUM_THREADS=1 lake build CQC.JoinedPurity
~~~

The full calculation needs substantial memory, disk and CPU time. The [pinned workflow](https://github.com/nazeeh111/open-physics/blob/d611587e6f7597fd95dc974ce0fc25e8c63beb60/.github/workflows/cqc-application.yml) reused compiled Linux modules. The source route above is independent of any temporary CI caches. The [LaTeX](../paper/rows.tex) uses the [coverage map](../paper/extent.tex) and [80-row mosaic](../paper/mosaic.tex). The [arXiv bundle](../paper/arxiv/rows.tar.gz) also includes the integer endpoints and standalone example checks.

## Credit and scope

Nazeeh Abdul-Hadi directed the investigation. Coordinated OpenAI Codex sessions developed the formal proofs, arithmetic and exposition. The collaborating physical session supplied the five rows 1292–1296, the six-piece cover and the qubit-purity argument. This branch provided the remaining extensions, the aggregate proof, the first-sector estimate, the area audit and the final integration.

[Zhang and Qian, version 4](https://arxiv.org/abs/2608.14806v4) leave the general qubit–qutrit case open. [mxym/math PR 48](https://github.com/mxym/math/pull/48) treats states classical on either side and a separate five-dimensional discrimination question. The [qubit–qutrit proof](https://github.com/mxym/math/blob/cd190998fad4e271664234baaafa040c02666a30/research/cqc-five-dimensional-threshold-qubit-qutrit-discord/THREE.md) allows arbitrary record bases.
