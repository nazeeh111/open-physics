# Small spans of local errors and a seven-qubit obstruction

[Illustrated paper](reach.pdf) · [LaTeX](reach.tex) · [Standalone source and checks](arxiv/reach.tar.gz) · [Try the classifier](checks/README.md) · [Lean coverage](../lean/README.md#small-spans-of-local-errors)

**How many different directions can errors take a state?** On five qubits the original state and all one- and two-site Pauli errors give 106 vectors. The physical space has 32 dimensions. Usually many of the vectors are redundant. For the W state the whole list spans just 26 dimensions. The six missing directions tell us something precise about the state that generated the list.

The paper gives three results. The third narrows [the seven-qubit qutrit problem](../README.md), which remains open.

## 1. A single minimum recognizes the W state

The W state is the equal sum of strings with just one bit set. A state is genuinely entangled if it does not split into a product across any cut. Starting with such a state on $n$ qubits, let $d_t$ be the number of dimensions spanned by the original vector and its images under errors on at most $t$ sites.

For every $1\le t\le n-2$,

$$
d_t \ \ge\ \sum_{j=0}^{t}\binom{n}{j}+\min\left\{\binom{n}{t},\binom{n}{t+1}\right\}.
$$

**Equality at just one allowed value of $t$ determines the state up to invertible one-qubit maps.** It must be equivalent to W. These local maps may change lengths and angles. They preserve the number of directions reached by the errors.

[Page 1](reach.pdf#page=1) states the theorem. [Figure 1](reach.pdf#page=2) counts 1, 11, 26 and 32 dimensions on five qubits. The [proof on pages 4 and 5](reach.pdf#page=4) groups bit strings by their number of ones. The [three shapes of the inclusion matrix](reach.pdf#page=5) explain why the middle layer requires a different argument.

## 2. All genuine five-qubit states missing four or more directions

There are five individual orbits and one family, allowing invertible local changes and site permutations. A pair rank is the Schmidt rank between those two sites and the other three. The last column counts the rank-three pairs whose single missing row is entangled.

| Form | Reached | Missing | Pairs of rank two | Entangled missing rows |
| --- | ---: | ---: | ---: | ---: |
| W | 26 | 6 | 10 | 0 |
| F22 | 27 | 5 | 2 | 0 |
| S | 28 | 4 | 4 | 0 |
| D | 28 | 4 | 1 | 3 |
| F211 | 28 | 4 | 1 | 0 |
| F1111 | 28 | 4 | 0 | 0 |

In the three [hub forms](reach.pdf#page=3) one of four leaves is excited. Its position chooses a two-component state at the hub. The digits count how often each distinct direction occurs. For four different directions, the classifier computes a cross ratio, a number that survives a common change of basis. Accounting for all orders of the four points removes the choice of labels.

The [two-site test](reach.pdf#page=7) uses both the interactions across the split and all nine single letters on the remaining triple. [Figure 4](reach.pdf#page=8) shows the rows being paired. The [rank-four proof](reach.pdf#page=9) excludes any state on the list with a full pair rank. [Figure 5](reach.pdf#page=10) distinguishes the two ways a pair can have rank two. [Pages 12–14](reach.pdf#page=12) verify the representatives and [solve the six hub equations](reach.pdf#page=13).

### Try a classification without writing any files

Use Python 3.10 or later in this directory. The programs have no third-party dependencies.

~~~sh
python3 -IB checks/classify.py --example F1111 |
  python3 -IB checks/classify.py - --json |
  python3 -IB audit/verify.py -
~~~

The classifier returns the permutation and every two-by-two matrix taking the example to a standard form. The independent checker applies these maps, multiplies out the tensor product, checks the ranks by a separate method and verifies all 32 amplitudes exactly.

For a new state, use the [input guide](checks/README.md). The tool accepts rational real and imaginary parts. It can compare two states and also recognizes W on 3 through 10 qubits. [Page 19](reach.pdf#page=19) gives an input whose true rank is 29. Dropping nine tests would incorrectly put it at the boundary of the classification.

## 3. What a seven-qubit code could miss

Suppose three logical dimensions could correct an arbitrary single-qubit error. Start with the code and its spin reversal. Apply every Pauli of **exactly** weight two to both and keep the originals. A missing vector is perpendicular to this entire span.

[Earlier work](../spectrum/README.md) proved that at most two dimensions can be missing and excluded products across the 35 cuts of size three versus four. The [new theorem](reach.pdf#page=3) excludes products across all 21 cuts of size two versus five, even if the two-qubit factor is itself entangled.

* For an **entangled pair**, an [alternating bilinear form](reach.pdf#page=15) makes a three-by-three compression vanish. The [strict bound on pair correlations](reach.pdf#page=16) would then require room for 34 independent directions in a 32-dimensional space.
* For **two fixed bits**, [one-site contractions](reach.pdf#page=17) force the five remaining qubits into the classification above. Four types fail a rank test immediately. The [last two types](reach.pdf#page=18) fail when the one-site equations are imposed in physical orthonormal bases.

The argument does not suppose the code is pure, nondegenerate, real or symmetric. It restricts vectors perpendicular to the enlarged span. That span could already fill the entire space, in which case this obstruction alone gives no contradiction. [Page 20](reach.pdf#page=20) states the remaining question.

## Reproduction

From this repository directory, with `pdflatex` installed, run

~~~sh
python3 -IB checks/bundle.py --replay --audit
~~~

The builder checks all archive members against the local source, typesets the extracted paper in a temporary directory and runs the standard examples and independent tests. Add `--match` for a byte comparison in the same TeX environment. Inside the standalone source archive, run `pdflatex reach.tex` three times at the top level and the [verification commands](checks/README.md#reproduce-the-checks) inside `anc` for the full 720-permutation exercise.

The [bilinear check](audit/slices.py) compares two systems of equations on 1,024 coordinates. The [identity checks](audit/identities.py) use all 32,768 ordered triples of five-qubit basis states and every Pauli string on five and seven sites. The [independent verifier](audit/verify.py) checks concrete positive transformations. See the [project ledger](../VERIFICATION.md#small-spans-of-local-errors) for the scope and file digests.
