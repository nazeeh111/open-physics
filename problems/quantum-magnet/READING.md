# Reading the proofs

Start with the [decision and remaining obstacle](FRONTIER.md). Each question below opens a manuscript. The ZIP links give individual pdfLaTeX sources in arXiv format. No arXiv submission or human peer review is implied. The [source audit](SOURCES.md) identifies external mathematical inputs. The [verification guide](VERIFICATION.md) lists failure modes, corrections and checks.

## The three-dimensional question

| Question and PDF | Result and scope | Source |
| --- | --- | --- |
| [Can a periodic Pauli crystal store a qubit?](paper/screening.pdf) | A polynomial upper bound under a local noise floor. An extension covers sufficiently weak noncommuting terms throughout the volume, with a temperature-dependent threshold and specified baths. | [TeX](paper/screening.tex) · [ZIP](arxiv/screening-arxiv.zip) |
| [Can a periodic crystal choose its own checks?](paper/program.pdf) | A local change of basis or a necessary density of free quantum degrees of freedom. An explicit ground-state program loses its visible geometry at positive temperature. | [TeX](paper/program.tex) · [ZIP](arxiv/program-arxiv.zip) |
| [How many checks must touch a qubit?](paper/incidence.pdf) | Five or fewer rule out long storage for binary CSS checks with complete thermal noise. Six suffice with a prescribed layout. The two-level experiment uses a simpler preparation and readout. | [TeX](paper/incidence.tex) · [ZIP](arxiv/incidence-arxiv.zip) |

The two obstruction arguments have different hypotheses. Screening assumes mutually compatible translates, with no degree-five cutoff. The incidence argument has no translation assumption. Its upper bound needs a low degree in one error sector on each qubit. Either argument suffices when its hypotheses hold.

## The prescribed hierarchy

| Question and PDF | Result and scope | Source |
| --- | --- | --- |
| [What does a local three-dimensional placement cost?](paper/grid.pdf) | A placement with sparse defect witnesses, a packing obstruction for dense contacts, and limits on identifying occupied sites with linear labels. | [TeX](paper/grid.tex) · [ZIP](arxiv/grid-arxiv.zip) |
| [Why do both error types contract?](paper/rectangles.pdf) | Nested linear codes, a geometric embedding, and a decoder using the same sequence of levels for both axes. The layout is supplied. | [TeX](paper/rectangles.tex) · [ZIP](arxiv/rectangles-arxiv.zip) |
| [Can an engineered hierarchy withstand imperfections?](paper/hierarchy.pdf) | A conditional stretched exponential lower bound and a polynomial preparation procedure for explicit contracting hierarchies with known, sufficiently weak perturbations. | [TeX](paper/hierarchy.tex) · [ZIP](arxiv/hierarchy-arxiv.zip) |
| [Can a periodic controller choose the layout?](paper/domains.pdf) | Conditional protection across fluctuating domains, two classical constructions and a field-induced reversal of a selected sheet. | [TeX](paper/domains.tex) · [ZIP](arxiv/domains-arxiv.zip) |

The six-check converse applies a local change of check presentation to the nested family. It transports the syndrome constraints and probabilities through the proof for the new energy function. Ground-space equivalence alone would give no such result. The programming example uses the simpler grid for a different purpose, to see what breaks upon promoting its layout to physical spins.

## Other obstructions and their limits

| Question and PDF | Result and scope | Source |
| --- | --- | --- |
| [Does a nonabelian group protect quantum information?](paper/gauge.pdf) | Channel bounds for the specified lattice gauge and twisted models. A separate finite-size criterion controls weak perturbations. | [TeX](paper/gauge.tex) · [ZIP](arxiv/gauge-arxiv.zip) |
| [Can one prepare the thermal state at fixed depth?](paper/formation.pdf) | A dichotomy for the specified frustration-free periodic Pauli class, with independent inputs. Discarding auxiliary spins is allowed. | [TeX](paper/formation.tex) · [ZIP](arxiv/formation-arxiv.zip) |
| [Can ordinary equilibrium order suffice?](paper/equilibrium.pdf) | A quasipolynomial upper bound when a classical distribution in a basis of fixed propagation radius attains the equilibrium free energy density. Uses an external planar theorem. | [TeX](paper/equilibrium.tex) · [ZIP](arxiv/equilibrium-arxiv.zip) |
| [When do equilibrium decompositions rule out storage?](paper/witness.pdf) | Branchwise isolation with uniform comparison to the thermal state. Includes neighborhoods of commuting two-site and three-qubit lists. | [TeX](paper/witness.tex) · [ZIP](arxiv/witness-arxiv.zip) |
| [Can approximate equilibrium miss a long-lived qubit?](paper/sector.pdf) | A four-dimensional example with a rare sector and matching leading lifetime exponent in a joint limit. The encoding pays a growing free-energy cost. | [TeX](paper/sector.tex) · [ZIP](arxiv/sector-arxiv.zip) |

## Tests of memory, noise and physical cost

| Question and PDF | Result and scope | Source |
| --- | --- | --- |
| [When do slow modes carry a qubit?](paper/criterion.pdf) | A spectral and erasure criterion for passive storage with a faithful stationary state. A shorter storage interval can turn a fixed advantage over one half into high accuracy. | [TeX](paper/criterion.tex) · [ZIP](arxiv/criterion-arxiv.zip) |
| [Can weak fields erase a pattern?](paper/patterns.pdf) | A sharp logarithmic upper bound on excess free energy per site and a static-field obstruction for prescribed visible patterns. | [TeX](paper/patterns.tex) · [ZIP](arxiv/patterns-arxiv.zip) |
| [What can local regions reveal?](paper/sideinfo.pdf) | A bound on information shared with a quantum reference, sharp field dependence and the lifetime of a qubit with a thermal address. | [TeX](paper/sideinfo.tex) · [ZIP](arxiv/sideinfo-arxiv.zip) |
| [Does a memory survive a change of bath?](paper/persistence.pdf) | Conditional transfer to a family of time-dependent baths with a budget on total interaction variation and repeated local faults. A second result tests classically controlled layouts. | [TeX](paper/persistence.tex) · [ZIP](arxiv/persistence-arxiv.zip) |
| [Do timed faults evade thermal tests?](paper/bursts.pdf) | Bounds for inserted faults under a time-independent local generator with a uniform depolarizing component. | [TeX](paper/bursts.tex) · [ZIP](arxiv/bursts-arxiv.zip) |
| [What is possible with four spins?](paper/cooling.pdf) | A sharp low-temperature exponent of $2/3$ under the commuting Pauli penalty budget and specified bath. Exact readout, comparison devices and a warning about perfect frequency resolution. | [TeX](paper/cooling.tex) · [ZIP](arxiv/cooling-arxiv.zip) |
| [How do four-spin interactions use a cooling budget?](paper/spins.pdf) | Optimal exponents at fixed size under specified rates and term-width constraints. Calibration errors and finite spectral resolution matter. | [TeX](paper/spins.tex) · [ZIP](arxiv/spins-arxiv.zip) |

## Three finite examples

### The slower magnet loses the qubit

![Four-spin comparison. As the temperature falls, the Ising ring has the longer relaxation time. The tetrahedral memory recovers the larger Bell overlap in the cold regime.](demo/comparison.svg)

At the shaded point, $\beta J=16$, the slowest mode of the Ising ring lasts **552 times longer**. With direct ground-space encoding and a wait of 40 time units, majority readout on the ring gives Bell overlap **0.499996**. Syndrome correction on the tetrahedron gives **0.992586**. A separable state can score at most one half. Could a better readout save the ring? [Section 12 of the spectral paper](paper/criterion.pdf#page=19) bounds the score of **every** ring encoding and recovery at this time by one half plus $3.19\times10^{-18}$. That last number comes from an inequality, beyond the precision of the plotted values.

Both models use four spins, the same incident energy budget per spin and the same independent thermal attempts on all three Pauli axes. The tetrahedron uses three-body interactions. Time is in inverse attempt rates. Lines join eight calculated points per curve. The paper also reports a separate projected encoding and static erasure test. This is a small-device comparison, with no inference about a growing material. [Data](runs/criterion.json) · [Matrix calculation](src/criterion.py) · [Independent calculation](tests/verify.py)

### What if the solid builds its own protection?

![Snapshots of the middle slice of a cube and the time evolution of the absolute staggered magnetization under two static field profiles.](demo/slabs.svg)

The two crystals start in the same checkerboard pattern and receive the same thermal updates. In one, a field favors alternating translations in slabs of width 12. At inverse temperature 0.50, the mean order after 192 attempts per spin falls to **0.0038** with the field and stays at **0.7502** without it. Cool the sample to inverse temperature 0.55 and the corresponding values are **0.7998** and **0.8537**. Each number averages four seeds on a cube of side 48. [Change the slab width or temperature](https://nazeeh111.github.io/open-physics/quantum-magnet/#view=slabs) · [Experiment protocol](notes/layers-protocol.md)

The [proof for visible patterns](paper/patterns.pdf) makes a separate statement. Under the specified thermal noise, there are arbitrarily weak static fields that erase a fixed contrast against a prescribed list of spatial patterns at long times. The observer may select the best match after seeing all the outcomes. A memory could still store a qubit in correlations that no pattern on the list reveals.

### When more spins cost time

Hide one half of a Bell pair among $2^b$ data spins. Each bit of the address comes from a majority vote by a large group of thermal spins. More voters make it harder for a fault on a few predetermined sites to spoil the address. Continuous resets have the opposite effect. Even the optimal final readout reaches 90% Bell overlap after a time asymptotic to $x/b^2$, with $0.10105 < x < 0.10665$ in mean reset times. This is a theorem for a particular encoding. All spins are independent and have zero Hamiltonian in this example.

[Try to recover the qubit](https://nazeeh111.github.io/open-physics/quantum-magnet/#view=address) · [Derivation](paper/sideinfo.pdf#page=9) · [Exact finite checks](experiments/address.py) · [Lean proofs](formal/Address.lean)
