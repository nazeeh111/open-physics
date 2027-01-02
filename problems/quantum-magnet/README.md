# Can a magnet remember a qubit?

A magnet can retain the sign of its magnetization. A quantum memory must also retain the phase between opposite answers. The test here is to store one half of a Bell pair in a solid at positive temperature and recover it later, with the other half untouched.

**The three-dimensional question remains open.** We found an obstruction for a broad class of repeating crystals and a sharp interaction count for a class of engineered memories. We found no fixed microscopic cell that gives the requested robust lifetime.

[Inspect the six checks](https://nazeeh111.github.io/open-physics/quantum-magnet/#view=contact) · [Read the main results](READING.md) · [Download the study](https://raw.githubusercontent.com/nazeeh111/open-physics/main/problems/quantum-magnet/quantum-magnet.zip) · [What would change the conclusion](FRONTIER.md)

## Why six checks matter

![Top view of a folded grid showing 48 junction qubits, and the six checks at qubit 834. Each row and column includes this qubit in addition to the four entries shown.](demo/contact.svg)

In a binary CSS memory a check assigns an energy cost to the wrong sign of a product of X operators or of Z operators. With at most five checks on each qubit, one can always choose a local flip that changes at most two signs. These flips can be ordered like walks on a graph. The [channel argument](paper/incidence.pdf) shows that enough such walks exist to erase quantum information under the stated thermal noise, even if a classical bit survives.

The dots mark the **48 qubits out of 17,244** where that choice fails in a small design. Each has three checks of each kind. In the table, every row and column also contains qubit 834. Each opposing pair overlaps twice, so its checks commute. The minus signs show what a single X error does.

Six checks can suffice in an [externally patterned family](paper/rectangles.pdf), with up to five qubits per check after the [local reduction](paper/incidence.pdf). For each fixed $0<\alpha<1$ the manuscript gives a passive storage bound of $\exp(\Omega(L^\alpha))$ on a sequence of side-$L$ tori at sufficiently low fixed temperature. The extension to weak imperfections uses specified stationary baths. Efficient preparation assumes the actual local terms and temperature are supplied. These are asymptotic results with large constants.

## What the experiment found

At time 2 in simulation, the folded grid recovered **230 of 512** Bell pairs and the toric control recovered **186 of 512** after greedy correction. Both used setting $s=4$, where $s$ is inverse temperature times the check penalty divided by $\log 2$. Matching the maximum total penalty touching a qubit keeps the grid at 4 and raises the toric setting to 6. The toric result then rises to **512 of 512**. Neither comparison establishes a practical advantage. [Explore the data](https://nazeeh111.github.io/open-physics/quantum-magnet/#view=contact) · [All settings and intervals](runs/thermal.tsv) · [Protocol](notes/contacts-protocol.md)

There is a separate reason to distrust these simple readouts. Two or three local errors can reverse a vote and leave separated defects. No single flip lowers their energy. The [voting appendix](paper/incidence.pdf) proves that with the stated ground-space start, both tested readouts approach Bell overlap **¼** at every fixed positive time as the grid grows. The storage theorem uses different preparation and recovery.

## What blocks a repeating crystal?

[Screening](paper/screening.pdf) bounds the storage time by a polynomial for mutually compatible translated Pauli checks on a three-dimensional torus, under a specified noise floor. The proof includes arbitrary encodings and final recoveries. [Programming](paper/program.pdf) asks whether extra spins can select a different check list in each region. A local change of basis defeats one class of programs. In an explicit example, entropy favors stopping the program early. Losing this visible order still leaves open the fate of a qubit hidden elsewhere.

## Check the work

Start with the [scope and proof dependencies](VERIFICATION.md), [external literature](SOURCES.md) or [reproduction guide](REPRODUCE.md). After extracting the download, run `python3 -B tests/verify.py` for a standard-library check and open `demo/index.html` for the interactive figures. The [manuscript index](READING.md) links PDFs and arXiv-format source bundles.

These are AI-assisted research drafts. The [Lean files](formal/README.md) verify selected lemmas. The complete arguments await human review. There is no hardware demonstration or claim of priority.
