# Yang–Mills spectra from Euclidean measurements

**Could one fixed lattice reveal a gap in the continuum?** Under explicit assumptions on how the Wilson fields at different scales represent the same theory, a common rate of decay on one infinite lattice would suffice. The lattice spacing can be fixed before choosing the observable. Deriving that rate for the interacting field remains open.

[Read the single-lattice test](output/pdf/words.pdf) · [Challenge the missing step](CHALLENGES.md#the-fixed-lattice-test) · [See all papers](ARTICLES.md) · [Reproduce the checks](REPLAY.md)

The four-dimensional **Yang–Mills existence and mass gap problem remains open**. Each proposed route requires estimates from the dynamics and a common construction with the physical properties in the [Clay statement](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6). The [source assessment](sources/AUDIT.md) distinguishes the upstream existence results, the assumptions of these papers and the outstanding problems.

## What disappears when the grid is observed?

Retain a sparse grid of measurements and ask how much dependence remains between distant links after seeing that grid. The answer can be exponentially small even when the original field is gapless. In a [Gaussian control](evidence/tests/pinning.log) the original correlation tends to one while the conditional correlation stays near 0.209. The grid itself can carry the slow mode.

| Read in order | What the argument does |
| --- | --- |
| [One Wilson step](output/pdf/pinning.pdf) | Proves exponential decay of mean conditional dependence at weak coupling, uniformly in the volume for a fixed grid in lattice units. |
| [Central defects and refinement](output/pdf/lifts.pdf) | Tracks the obstruction to lifting links to a covering group. Under the stated history estimates, a rate at one level propagates to all finer levels with a common physical lower bound. |
| [A single lattice test](output/pdf/words.pdf) | Compares renormalized continuum measurements to observations on fixed lattices, assuming quantitative marked expansions and matching. Section 6 proposes a test using one random update. |
| [Components and the vacuum](output/pdf/components.pdf) | Treats disconnected groups with simple Lie algebra and identifies the vacuum line and nonzero positive spectrum from the specified continuum laws. Those properties alone allow energies arbitrarily close to zero. |

The [component check](checks/components.py) illustrates why the global form of the group matters. It tests 20,736 cubes with a nontrivial action of the components on the center of the cover. Omitting that action gives [3,025 failures](evidence/tests/components.log).

## How much can two time slices predict?

The [sharp probability theorem](output/pdf/angles.pdf) computes the largest possible correlation between two finite lists given conditional bounds on their pairs. Gaussian variables attain the bound for every rectangular array. Each individual coefficient can tend to zero while a collective mode becomes almost perfectly predictable.

The [two-sided Wilson test](output/pdf/cuts.pdf) measures the joint effect of changing two links. It bounds a sum of squared responses by eight times the log of a thermal trace, up to a controlled integration error. Running the prediction in both time directions also lets the measurement window grow in proportion to the period. Section 6 shows why the quadratic bound alone leaves the mass gap open.

A second route uses [three log partition functions](output/pdf/cooling.pdf#page=11). The three time lengths are $c\log P$, $P$ and $2P$ on a spatial cube of side $P$. The combination cancels the vacuum energy and any common multiplicity of levels. Under the paper's locality and matching hypotheses, a saving of a factor $P^\delta$ relative to the spatial volume would imply a mass of at least $\delta/c$. [Thermal Wilson words](output/pdf/complex.pdf) proves a supporting bound for complex times. The dynamical saving remains open.

## The effect of order

Suppose each position in one list interacts in the bounds with just two neighboring positions in the other list. Both nonzero bounds are $1/2$. At each pair we condition on the entries already seen in the two lists. Changing the reading order changes those conditioning sets. The large-list optima are different.

| Order of the two lists | Test on 8,192 sites | Exact limiting optimum |
| --- | ---: | ---: |
| Same direction | 0.8660066 | $\sqrt{3}/2$ |
| Opposite directions | 0.7999857 | $4/5$ |

The middle column is a lower bound from a single input vector. The proof gives the upper bound and Gaussian equality cases. The opposite order also gives a way to add small errors from rare observations without a factor growing with the number of links.

Run this from the directory containing this README with Python 3.11 or later. It needs only the standard library.

```sh
python3 -IB checks/angles.py
```

The [recorded output](evidence/tests/angles.log) includes 424 exact Gaussian partial-correlation checks, bounded tests on discrete laws and a mode whose correlation tends to one.

## From a slice to a physical energy

* **On a fixed spatial lattice**, [The first gauge-invariant band](output/pdf/band.pdf) proves a lower bound uniform in the volume for compact connected groups with nonabelian simple Lie algebra in an explicit strong-coupling regime. For the defining representation of $\mathrm{SU}(2)$ the bottom of the band is $6-71J^2/840+O(J^4)$ in the paper's units. The infinite-volume edge has no eigenvector. The spatial continuum limit requires additional control outside this regime.
* **On the Wilson trajectories**, [the three-strip test](output/pdf/angles.pdf#page=8) uses one distant strip and two nearby strips at a fixed physical separation. For a positive proportion of positions, one needs bounded amplification of the conditional pair estimates and a small integrated error. [Finite conditional tests](output/pdf/collars.pdf) explains how to change resolution without assuming that the blocked measure is reflection positive.
* **On the physical Hilbert space**, the [Lean development](formal/README.md) relates positivity of a matrix at three times to the absence of spectrum in an interval above zero. It also tracks passage from finite readings to a total family of physical states. The [joint replay](evidence/lean.json) checks 127 theorem reports across 23 modules. The Wilson estimates and reconstruction inputs are explicit hypotheses.

A lower bound for a resampling algorithm can be too strong. For $\mathrm{SU}(4)/\{\pm I\}$, [a magnetic twist](output/pdf/flux.pdf) defeats one proposed test over all exterior configurations. This is an obstruction to that test. The physical Hamiltonian may still have a gap.

## Read, reproduce or challenge

[All papers and source archives](output/yang-mills-preprints.zip) · [Individual sources](output/arxiv/) · [Lean proofs](formal/) · [Calculations](checks/) · [Source assessment](sources/AUDIT.md) · [Review findings](review/README.md)

The PDFs are conventional single-column AMS manuscripts. Each source ZIP builds independently with pdfLaTeX. These are research drafts. The [credits](CREDITS.md) explain the use of AI in the arguments and reviews. No Clay decision or arXiv submission is implied.
