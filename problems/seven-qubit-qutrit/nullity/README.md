# How many Pauli checks can be certain on one encoded state?

[Illustrated paper](nullity.pdf) · [Offline guide](illustrated.html) · [LaTeX](nullity.tex) · [Source and checking programs](arxiv/nullity.tar.gz) · [Verification guide](checks/README.md)

**At most four independent checks, even for one input.** If seven qubits can protect a qutrit against an arbitrary error on one qubit, none of the encoded states can give certain answers to five independent Pauli checks. This holds after rotating any of the seven qubits separately. It also holds when the code has nonzero low-weight Pauli averages.

**The existence question remains open.** We have a restriction on what any possible code could contain. We have no reason to assume that every code must contain the kind of vector excluded here.

## What the bound means

A qutrit has three independent logical states. An encoding must protect every superposition of them. A Pauli check measures a product of one-qubit observables and returns a plus or minus sign. If a state always gives one of the two answers, the check has a definite value on it. A new check is independent if it cannot be obtained by multiplying the earlier ones, even up to a phase.

Start with the 128-dimensional space of seven qubits. Five independent checks with definite answers would successively reduce the allowed space to 64, 32, 16, 8 and then 4 dimensions. The theorem rules out even one encoded vector in **any** such four-dimensional space. Its other two logical directions were free to use all 128 dimensions. In the terminology of stabilizer nullity, seven minus the number of independent definite checks is at least three for every nonzero word.

For example, measure seven independent commuting Pauli checks. This measurement may have an entangled eigenbasis. At least four strings of answers must be possible. If there are exactly four, their bitwise exclusive-or cannot be zero. For ordinary separate measurements on the seven qubits, the earlier bounds are [eleven outcomes](../support/README.md) in general and [nineteen](../sparse/README.md) when all 210 low-weight means vanish.

## A short route through the paper

Each independent commuting check with a prescribed sign halves the number of available dimensions.

$$
128 \longrightarrow 64 \longrightarrow 32 \longrightarrow 16
\longrightarrow 8 \longrightarrow 4.
$$

Start with [page 2](nullity.pdf#page=2). The picture shows the restriction on the first input and the freedom left to the other two. The small matrix below it shows exactly which entries must vanish and which must agree.

| Page | What to look for |
| --- | --- |
| [5](nullity.pdf#page=5) | Edges that meet give anticommuting measurements. Three disjoint edges give a commuting triple. |
| [7](nullity.pdf#page=7) | The three graphs describe possible choices of basis under the five-check assumption. |
| [9](nullity.pdf#page=9) | In the four-column example, a missing measurement outcome leaves at most one direction for the companions in that block. |
| [20](nullity.pdf#page=20) | Swapping the probabilities 3/4 and 1/4 changes the average sign from +1/2 to −1/2. |
| [22–23](nullity.pdf#page=22) | The table and final diagram account for the 129 groups and the branches within them. |
| [24](nullity.pdf#page=24) | Why the result leaves the general existence question open. |

The [chart and overview](illustrated.html) are a single HTML file. Download and open the file to view it offline. The mathematical paper includes all five figures in its LaTeX source.

## Why checking three graphs is enough

We assume that one encoded vector has five definite checks and look for a contradiction. Those checks leave two auxiliary qubits worth of coordinates. The squared Pauli averages on two qubits have a useful description as probabilities of pairing six points. It tells us how to add two more checks to choose a convenient basis. The original encoded vector need not obey those two extra checks.

The small-correlation bounds from the [earlier paper](../paper/qutrit.pdf) force at least one such extension into three graph classes. The checker tests every labelled graph on seven vertices and verifies every map to a smaller list of check spaces. This change of coordinates applies only under the five-check hypothesis.

## Where the contradiction comes from

Fix the first state and ask whether there could be two independent companions. They must give the same average answer for each tested error, and the error must have zero transition amplitude between distinct logical basis states. Two independent columns have at least one nonzero two-by-two determinant. These determinants are called minors. Many branches end by forcing all the minors to be zero or confining the two columns to too few measurement sectors. Four cases use direct comparisons of probabilities in the plus and minus sectors.

The programs cover 129 groups. A separate checker replays the successful integer deductions. The [Lean files](../lean/README.md) verify selected arguments. The paper and exact finite calculations are still needed for the complete theorem.

## Reproduction

Use Python 3.11 or later and a C++17 compiler as described in the [verification guide](checks/README.md). From this directory run

~~~sh
python3 -IB checks/run.py
python3 -IB audit/verify.py
python3 -IB checks/bundle.py
~~~

The last command checks the source archive and compiles the paper from the extracted files with pdfLaTeX. In a matching TeX environment add `--match` for a byte comparison. Add `--replay --audit` to run both mathematical checks on the extracted source.
