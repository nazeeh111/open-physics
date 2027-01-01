# Why the three-dimensional question is still open

**Decision, 1 January 2027.** Stop this line of attack at the distinction between a specified pattern and a thermally stable material. The results below give reasons to abandon particular designs. They leave a substantial gap even in the model with classical control spins. Extrapolating the numerical curves would not narrow it.

## The experiment that matters

Use one finite cell in three dimensions, fixed local dimension, range, strength and number of interactions per site, and fixed positive temperature. Store half of a Bell pair. The other half stays untouched. Allow one preparation and one deterministic final recovery. Require protection for both bit and phase through times $\exp(c L^\alpha)$ with $c,\alpha>0$, including in a size-independent neighborhood of weak local errors. A channel close to identity in diamond norm protects arbitrary inputs with a reference. Overlap at most one half plus a vanishing error excludes even a constant quantum advantage. Between these tests, specify the allowed accuracy, preparation cost and dynamics.

## The strongest claims and their boundaries

1. **A restricted impossibility proof.** [Screening, Theorem 1](paper/screening.pdf) treats a fixed list of mutually compatible translated Pauli checks on a three-dimensional torus, with local functions of their signs. A specified set of thermal transitions at every site, including zero frequency, makes the entire channel close to a measurement followed by preparation in polynomial time. This permits stable classical information and arbitrarily many logical qubits. The extension to small noncommuting perturbations has additional bath hypotheses.
2. **A threshold for a different resource.** [Six checks, Theorem 1](paper/incidence.pdf) counts occurrences in the actual Hamiltonian. In a binary CSS list, if each qubit sees at most two checks of at least one type, an accessible commuting basis suffices to destroy quantum information. Six checks can suffice on an engineered, nonperiodic family. The existence argument uses [nested codes](paper/rectangles.pdf) and [thermal histories](paper/hierarchy.pdf). All constants are allowed to depend on the chosen exponent and temperature. The finite comparison supplies no useful system size or temperature for that theorem. In fact the voting appendix proves that both tested readouts from a clean ground space tend to Bell overlap $1/4$ at any fixed positive time as size grows. They cannot substitute for the theorem's decoder.
3. **A last test of spontaneous organization.** [Programming, Theorem 1 and Corollary 1](paper/program.pdf) follow local changes of the classical program, including costly configurations. In the absence of a local pair of incompatible data operations preserving every check, the switches can be removed by a bounded-depth change of basis. If the resulting polynomial bound fails, bounded patches carrying exact local qubits must be common in the sense specified there. Even this stronger necessary condition can concern expendable degrees of freedom.

These are manuscript proofs, subject to the cited mathematical inputs and review. [The source audit](SOURCES.md) compares the closest external results. The [path data](runs/thermal.tsv), small counterexamples and [Lean lemmas](formal/README.md) have narrower scope.

## Where the attempted construction fails

The [explicit controller](paper/program.pdf) selects a hierarchy in ground sectors. With geometry fixed, an isolated reader can make sparse errors at every scale and the data still admit a conditional storage theorem. In the mobile system, stopping at level $h$ violates order $L^3/M^{2h}$ geometric tests but frees order $L^3/M^h$ register pairs. At any fixed inverse temperature a sufficiently large fixed $h$ makes entropy win. The intended visible geometry is exponentially rare in volume. This calculation depends on leaving unused spins idle.

Pinning idle spins changes that comparison. It supplies no estimate on broken wires, the data contribution to the probability of each program, or on motion between programs. More generally, losing a visible pattern fails to rule out a different encoded qubit. The [four-dimensional counterexample](paper/sector.pdf) also explains why an accurate bulk approximation to equilibrium can miss the sector deliberately occupied by an encoder.

## What would justify reopening

* **Construction.** Produce one fixed local rule and a joint thermal estimate for the program and data. For a block-diagonal program $a$, the statistical weight includes $e^{-\beta E(a)}\operatorname{Tr}e^{-\beta H_{\rm data}(a)}$. A viable argument must control moving defects that alter the decoded axes, both before and after local transitions. It must address static imperfections and an accessible initialization. A comparable estimate in a genuinely noncommuting model would bypass the classical program entirely.
* **Obstruction.** Show how to remove the exposed local qubits consistently across neighboring program words, or prove that transport between words erases every noncommuting logical algebra. A proof must cover rare initial sectors, coherent inputs and unrestricted final recovery. A result confined to this control model would still leave the general Hamiltonian problem.

The decisive quantity is the survival of two incompatible observables of the **same** stored qubit. Further barriers, colder finite trials or more elaborate ways to select a perfect ground-state layout alone would leave this decision unchanged.
