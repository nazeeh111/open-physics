# Can a magnet remember a qubit?

A permanent magnet can remember which way it points. A quantum memory must also preserve the phase between opposite answers. Can the same small interaction pattern, repeated throughout a three-dimensional solid, protect both for a time that grows as a stretched exponential of its size, without a controller?

**The general question remains open.** The [main paper](paper/screening.pdf) gives a negative answer for periodic arrays of commuting Pauli checks on a three-dimensional torus under specified thermal noise. The bound covers every way of encoding one qubit, even when the number of available logical qubits grows. A separate [positive result](paper/hierarchy.pdf) assumes a hierarchy built into the sample.

[Explore nine interactive figures](https://nazeeh111.github.io/open-physics/quantum-magnet/#view=match) · [Main proof](paper/screening.pdf) · [Download the whole study](https://raw.githubusercontent.com/nazeeh111/open-physics/main/problems/quantum-magnet/quantum-magnet.zip) · [Reproduce the results](REPRODUCE.md) · [Check the assumptions](VERIFICATION.md)

## The slower magnet loses the qubit

![Four-spin comparison. As the temperature falls, the Ising ring has the longer relaxation time. The tetrahedral memory recovers the larger Bell overlap in the cold regime.](demo/comparison.svg)

At the shaded point, $\beta J=16$, the slowest mode of the Ising ring lasts **552 times longer**. With direct ground-space encoding and a wait of 40 time units, majority readout on the ring gives Bell overlap **0.499996**. Syndrome correction on the tetrahedron gives **0.992586**. A separable state can score at most one half. Could a better readout save the ring? [Section 12 of the spectral paper](paper/criterion.pdf#page=19) bounds the score of **every** ring encoding and recovery at this time by one half plus $3.19\times10^{-18}$. That last number comes from an inequality, beyond the precision of the plotted values.

Both models use four spins, the same incident energy budget per spin and the same independent thermal attempts on all three Pauli axes. The tetrahedron uses three-body interactions. Time is in inverse attempt rates. Lines join eight calculated points per curve. The paper also reports a separate projected encoding and static erasure test. This is a small-device comparison, with no inference about a growing material. [Data](runs/criterion.json) · [Matrix calculation](src/criterion.py) · [Independent calculation](tests/verify.py)

## What makes a slow mode quantum?

Imagine sending one half of a Bell pair into the solid and locking the other half away. After an uninterrupted wait, recover one qubit from the solid. Its overlap with the original Bell pair tests both kinds of error. The target is to stay a fixed amount above one half for at least $\exp(cL^\alpha)$ at a fixed positive temperature as the side length $L$ grows, with fixed $c,\alpha>0$.

* **What can go wrong in a crystal?** Local thermal defects can conceal the changes made while moving a logical error through a narrow strip. The proof finds enough such operations that only mutually commuting observables can remain protected. At fixed accuracy the full channel approaches a measurement followed by state preparation in polynomial time. Classical order may persist much longer.
* **What would count as success?** The [two-copy test](paper/criterion.pdf) represents a slowly decaying operator by a vector on two mathematical copies of the system. Discard one entire copy. If a qubit can still be recovered from a suitable pair of slow vectors, the physical sample can preserve entanglement. The second copy is a calculation tool.
* **Could the solid organize its own protection?** Two [periodic classical rules](paper/domains.pdf) select structure on many length scales. One loses to entropy. The other has a sparse set of constraints that a small field can overwhelm. The calculations explain a failure of these rules. They leave room for other ways to organize quantum order.

## What if the solid builds its own protection?

![Snapshots of the middle slice of a cube and the time evolution of the absolute staggered magnetization under two static field profiles.](demo/slabs.svg)

The two crystals start in the same checkerboard pattern and receive the same thermal updates. In one, a field favors alternating translations in slabs of width 12. At inverse temperature 0.50, the mean order after 192 attempts per spin falls to **0.0038** with the field and stays at **0.7502** without it. Cool the sample to inverse temperature 0.55 and the corresponding values are **0.7998** and **0.8537**. Each number averages four seeds on a cube of side 48. [Change the slab width or temperature](https://nazeeh111.github.io/open-physics/quantum-magnet/#view=slabs) · [Experiment protocol](notes/layers-protocol.md)

The [proof for visible patterns](paper/patterns.pdf) makes a separate statement. Under the specified thermal noise, there are arbitrarily weak static fields that erase a fixed contrast against a prescribed list of spatial patterns at long times. The observer may select the best match after seeing all the outcomes. A memory could still store a qubit in correlations that no pattern on the list reveals.

## When more spins cost time

Hide one half of a Bell pair among $2^b$ data spins. Each bit of the address comes from a majority vote by a large group of thermal spins. More voters make it harder for a fault on a few predetermined sites to spoil the address. Continuous resets have the opposite effect. Even the optimal final readout reaches 90% Bell overlap after a time asymptotic to $x/b^2$, with $0.10105 < x < 0.10665$ in mean reset times. This is a theorem for a particular encoding. All spins are independent and have zero Hamiltonian in this example.

[Try to recover the qubit](https://nazeeh111.github.io/open-physics/quantum-magnet/#view=address) · [Derivation](paper/sideinfo.pdf#page=9) · [Exact finite checks](experiments/address.py) · [Lean proofs](formal/Address.lean)

## Nine papers

Each PDF has a standalone pdfLaTeX source bundle. The papers are AI-assisted research drafts for scrutiny. They have not been peer reviewed or submitted to arXiv. The [literature audit](SOURCES.md) distinguishes external results, mathematical inputs and questions of priority.

| Question | Result and scope | Source |
| --- | --- | --- |
| [Can a periodic Pauli crystal store a qubit?](paper/screening.pdf) | A polynomial upper bound under a local noise floor. An extension covers sufficiently weak noncommuting terms throughout the volume, with a temperature-dependent threshold and specified baths. | [TeX](paper/screening.tex) · [ZIP](arxiv/screening-arxiv.zip) |
| [When do slow modes carry a qubit?](paper/criterion.pdf) | A spectral and erasure criterion for passive storage with a faithful stationary state. A shorter storage interval can turn a fixed advantage over one half into high accuracy. | [TeX](paper/criterion.tex) · [ZIP](arxiv/criterion-arxiv.zip) |
| [Can ordinary equilibrium order suffice?](paper/equilibrium.pdf) | A quasipolynomial upper bound when a classical distribution in a basis of fixed propagation radius attains the equilibrium free energy density. Uses an external planar theorem. | [TeX](paper/equilibrium.tex) · [ZIP](arxiv/equilibrium-arxiv.zip) |
| [Can a periodic controller choose the layout?](paper/domains.pdf) | Conditional protection across fluctuating domains, two classical constructions and a field-induced reversal of a selected sheet. | [TeX](paper/domains.tex) · [ZIP](arxiv/domains-arxiv.zip) |
| [Can an engineered hierarchy withstand imperfections?](paper/hierarchy.pdf) | A conditional stretched exponential lower bound and a polynomial preparation procedure for explicit contracting hierarchies with known, sufficiently weak perturbations. | [TeX](paper/hierarchy.tex) · [ZIP](arxiv/hierarchy-arxiv.zip) |
| [What is possible with four spins?](paper/cooling.pdf) | A sharp low-temperature exponent of $2/3$ under the commuting Pauli penalty budget and specified bath. Exact readout, comparison devices and a warning about perfect frequency resolution. | [TeX](paper/cooling.tex) · [ZIP](arxiv/cooling-arxiv.zip) |
| [Can weak fields erase a pattern?](paper/patterns.pdf) | A sharp logarithmic upper bound on excess free energy per site and a static-field obstruction for prescribed visible patterns. | [TeX](paper/patterns.tex) · [ZIP](arxiv/patterns-arxiv.zip) |
| [Does a memory survive a change of bath?](paper/persistence.pdf) | Conditional transfer to a family of time-dependent baths with a budget on total interaction variation and repeated local faults. A second result tests classically controlled layouts. | [TeX](paper/persistence.tex) · [ZIP](arxiv/persistence-arxiv.zip) |
| [What can local regions reveal?](paper/sideinfo.pdf) | A bound on information shared with a quantum reference, sharp field dependence and the lifetime of a qubit with a thermal address. | [TeX](paper/sideinfo.tex) · [ZIP](arxiv/sideinfo-arxiv.zip) |

## Try it

Download the [offline figures](https://raw.githubusercontent.com/nazeeh111/open-physics/main/problems/quantum-magnet/demo/index.html) and open the saved HTML file. In the [full download](https://raw.githubusercontent.com/nazeeh111/open-physics/main/problems/quantum-magnet/quantum-magnet.zip), open `demo/index.html` to keep the links to the nine PDFs. No server is required. Follow a logical error through a cubic code, vary the temperature in the Bell test or compare the same thermal updates at three applied fields.

To recalculate the 16 Bell scores in the first figure, run this in the extracted folder with Python 3.10 or later. It uses only the standard library.

```sh
python3 -B tests/verify.py
```

The [reproduction guide](REPRODUCE.md) covers the full simulation suite, randomized controls and clean PDF builds. The [Lean files](formal/README.md) check selected lemmas. The [verification record](VERIFICATION.md) lists proof dependencies, failed approaches and specific places where an independent check could change a conclusion.
