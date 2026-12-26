# Two endpoint inequalities for the cap

[CapProved.lean](certificates/CQC/CapProved.lean) assembles the fixed
tests at $d=1/20$ and $d=0$. The resulting theorem
`CQC.Cover.Weyl.cap_region` proves the regional estimate with constant
$1/500$ for

$$
 0 < x \le z,\qquad x^2+z^2<1,\qquad z\ge 1999/2000 .
$$

This is a regional input to the
[all-rank implication](CQC/ComparisonInputs.lean). The conclusion about
measurement mutual information on the entire disk also needs the other
regional estimates. See [the paper](../paper/cover.tex) for the
computer-assisted proof and [the comparison guide](Comparisons.md)
for the formal interfaces.

## What is checked

Each row below names a theorem in `CQC.Cover.Weyl` after regeneration.

| Archive | Fixed parameter | Polynomial inequality | Physical test |
| --- | ---: | --- | --- |
| [H00](../checks/cover/endpoints/H00.gz) | $1/20$ | `FinalH00.polynomial_test` | `FinalH00.endpoint` |
| [H01](../checks/cover/endpoints/H01.gz) | $0$ | `FinalH01.polynomial_test` | `FinalH01.endpoint` |

The two entries have different denominators. In particular the archive
suffix is not the value of the parameter. With $P_d$ denoting the
polynomial in [WeylCap](CQC/WeylCap.lean), the shared trace list has
cost $-mP_0$, where $m=9\cdot10^{25}$. Appending the mixed correction
gives $-mP_{1/20}$. Repeating the shared list gives $-2mP_0$. All three
identities are polynomial equalities in the Fourier coefficients.

The orbit sum has 36 terms. The trace summaries negate the input cost.
Consequently the trace part is $36mP_{1/20}$ or $72mP_0$, respectively.
The other summaries are nonpositive in real part. Their sources are four
ordinary Gram forms, three Gram forms with the scalar interval factor,
and the two centering identities. The terminal permutation check proves
that the trace and other summaries add to zero. Taking real parts and
dividing by the positive scalar proves each test.

The 58 generated modules comprise 14 positive matrices, 14 lifts,
14 conversions to signed coefficient lists, four centering checks, the
trace formula, nine trace collections and two final cancellations.
[Gram.md](Gram.md) describes the positivity certificates.
[Ledger.md](Ledger.md) describes the routing and cancellation rules.
The endpoint-to-region step uses the
[signed scalar estimates](Edge.md). There is no lower bound on the rank
of the represented qutrit density.

## Reproduction

Use the pinned Lean project and Python 3.10 or newer. Start in the Lean
directory with the project dependencies installed. The output path must
be new. The checker writes its generated files there and does not edit
the inputs.

~~~sh
lake build CQC.WeylRecords
out="$(mktemp -d)"
lake env python3 -B certificates/cap_replay.py "$out/cap"
cmp "$out/cap/reports.txt" certificates/cap-axioms.txt
~~~

The [generator](certificates/cap_replay.py) first verifies the input
archive digests and reconstructs the Lean sources. It compares all 58
files to the [source manifest](certificates/cap-source.sha256), checks
them in dependency order, and checks the assembly file last. The
[dependency report](certificates/cap-axioms.txt) lists the declarations
printed by the completed checks. The optional flag `--generate-only`
stops after source comparison. Hashes and the independent Python
coefficient expansion support reproduction. Neither serves as a Lean
proof of an inequality.

Nazeeh Abdul-Hadi directed the investigation. The formalization by Codex
combines the companion physical reduction and comparison interfaces with
the signed cap estimate, the Weyl expansion, and the kernel-checked
integer certificates. The numerical inputs are the original witnesses
of the [companion proof](../checks/cover/README.md).
