# Reproducing the two restrictions on a single codeword

The paper asks whether a particular seven-qubit state could belong to a pure code protecting a qutrit. Two additional independent states would have to complete the code. Both proofs rule out such a completion under a specified hypothesis about the first state.

The first hypothesis says that at most eighteen bit strings can occur in some choice of measurement bases. The second says that one state obeys five independent commuting Pauli checks. The other two states have no support or stabilizer restrictions. Neither proof establishes that all codes must have a state of one of these types.

## Run the checks

In the repository, use the directory containing this guide. In the source archive the same directory is `anc/checks`. Python 3.11 or later and a C++17 compiler such as Clang with signed 128-bit integers, population counts, trailing-zero counts and `-ftrapv` suffice. Set `CXX` to the compiler executable if needed. The code uses the Python standard library and creates compiled programs in temporary directories.

```sh
python3 -IB run.py
python3 -IB verify.py
python3 -IB eighteen.py
python3 -IB ../audit/extra.py
python3 -IB equator.py
python3 -IB ../audit/exterior.py
python3 -IB damage.py
```

The first four commands check the support theorem. The next two check the stabilizer theorem using the support theorem. The last command checks rejection of thirteen damaged inputs or invalid steps and compares contractions with explicit Pauli sums. Check a process's exit code. A partial log or an interrupted computation does not certify the corresponding claim.

## Support theorem

Use any of these arguments with either `run.py` or `verify.py` to check a stage on its own.

| Argument | What the stage verifies | Expected result |
| --- | --- | --- |
| `--stage arrays` | Generate the binary supports, including unequal positive probabilities | 31 representatives at size 16 and no feasible support at size 17 |
| `--stage angles` | Cover complex phases and amplitude ratios | 963 matching choices covered, with 38 charts |
| `--stage planes` | Test whether the companion states can be independent | 107 terminal systems, including 95 minor calculations after substitutions |

The first stage can take the longest. The first search keeps 695 sixteen-point arrays before mapping them to the representatives. The second keeps 4,966. Different partial tests give different intermediate lists. At size seventeen the first search finds one array and the second finds two, each with a pair of adjacent strings of total probability exactly one eighth. Measuring the last qubit in the conditional direction violates the strict product probability bound cited in the paper.

For separate computational jobs the two array executables support a third-column prefix index. Compile the files using the options in the drivers. For example, on a system with Clang the following runs a single prefix at size seventeen.

```sh
clang++ -std=c++17 -O3 -ftrapv arrays.cpp -o arrays
./arrays 17 0
clang++ -std=c++17 -O3 -ftrapv ../audit/extend.cpp -o extend
./extend 17 0
```

Each invocation writes the surviving supports to standard output and counts to standard error. For sizes 16 and 17 the first program has 89 and 170 prefixes, the second 69 and 81. Indices start at zero. The first four counts for depths zero through three are repeated in each job. Add the counts for depths four through seven across all jobs. Record the source and executable hashes with each result if retaining checkpoints. The drivers use an unsplit traversal and check the complete lists, including the subsequent tests on survivors.

### Phase data

`cases.json` gives `sets` as ordered lists of sixteen integers. The least significant bit denotes the first site. Its `charts` records are `[j,k,p,m,X]`. The support number j and chart label k start at zero. Labels need not be consecutive. The p phase variables have modulus one and the m magnitude variables are strictly positive. Each of the sixteen rows in X gives an initial sign followed by exponents in those p+m variables. The resulting signed monomial is a coordinate of the **conjugate** word up to common scale. Positive variables in list 7 also satisfy the quadratic relation given in the paper.

The first calculation uses integer row and column operations on the angular equations. The independent calculation uses integer lattices of relations. Both allow the overall phase, seven local phase rotations and actual permutations of the entries induced by isometries of the binary cube. Neither imposes equal phases among different entries for convenience.

### Companion equations

In `rows.py` and `split.py`, M denotes equations on the remaining free rows, Z is the physical reconstruction matrix called T in the paper, and D labels the remaining rows. H records signed monomial relations with a final sign bit. The software uses `(row, exponent)` as a column of a matrix over the rationals. For the determinant tests the row index becomes an unordered pair, with the sign from ordering its two members. A one-term equation forces all monomial multiples of that minor to vanish.

`guide.json` supplies 2,425 instructions for the independent program. A record has a support index, chart label and a list of operations read in depth-first order. The program in `../audit/interpreter.py` checks the operations using independently generated equations. The data supply no conclusion that the reader may accept on trust.

| Instruction | Meaning and check |
| --- | --- |
| `c` | Collect signed monomials using the active relations |
| `r`, `a` | Compute a rational row basis, optionally keeping the earlier rows as well |
| `p` | Substitute a sequence of monomial pivots, also in every physical row |
| `zero`, `branch` | Prove that a specified row must vanish outside previously excluded cases, after processing any new cases |
| `factor` | Check the zero branch before adding quotient equations on the complement |
| `square` | Verify the square relation and examine its roots |
| `covered` | Check inconsistency or implication of an excluded family |
| `dimension`, `parity`, `cell`, `support`, `self` | Check a contradiction from the remaining rows or a transition of the first state |
| `end` | Recompute the terminal equations |

Five systems end by a transition, nine by earlier sign exclusions, one by the five-row test and one by the four substitutions of the sector calculation. The latter four and the 91 ordinary systems give 95 minor tests. Of these, 93 use linear equations alone and two use the four-index Plücker relation. The first program uses the majority-bit formula for the cubic. The second computes the local tensor entries and fits the first triangle. A discarded large equation cannot by itself give a contradiction.

### Eighteen outcomes

The separate drivers `eighteen.py` and `../audit/extra.py` accept `--stage arrays` or `--stage phases`. Their data are in `eighteen.json` with seven supports and 22 charts. The labels zero through six here are separate from those in `cases.json`. A chart has the form `[j,h,k,p,m,X]` with the same convention as before and an additional index for the angular choice. The interval search is compiled with `-DEIGHTEEN`. It compares strict probability inequalities on the unknown masses. The second C++ implementation, `arrays18.cpp`, instead compares all equal-count column orders and uses the integral rows for the binary rank test in the manuscript.

For the chart check, groups of four terms are allowed to have two different lengths. There are 50 matching choices. Thirteen charts fail the transition conditions, and nine require linear equations on the companions. For the latter cases, `steps.json` gives the checkable initial relations and 199 instructions. Elimination shared by the whole chart occurs before specialization to a branch. The two implementations independently recover the necessary initial relations.

## Stabilizer theorem

`five.py` and `../audit/planes.cpp` enumerate 2,667 binary planes at each of four graph roots. The paper cites the earlier proof of the graph reduction. Each program tests all 1,820 four-column determinants and finds 240 identically zero, 1,520 quadratic products and 60 commuting-plane translates. The first program checks equivalence of the five checks by the local binary column spaces. The second constructs a linear map of the 32 words and verifies all physical supports under one site permutation.

Six check spaces remain. One is excluded by spin reversal. Of the other five, one needs two phase families, so there are six final calculations. The two programs choose different bases. `equator.py` uses a binary symplectic frame. `../audit/physical.cpp` builds the actual basis and tests each operator on all 128 columns. `../audit/exterior.py` then reconstructs the three-row determinants. In the order of the paper the first program excludes 45, 66, 66, 15, 15 and 21 minors. The second excludes 120, 66, 66, 28, 15 and 21. The different counts record the use of different eliminations before taking minors. In each case every minor of the two columns vanishes.

## Dependencies and scope

The proof uses the earlier sixteen-outcome theorem, exclusion of separated supports, strict product probability bound, spin and cubic relations, graph classification, exclusion of stabilizer qubits, logical parity lemma and exclusion of a common nonidentity Pauli. The manuscript identifies the exact earlier revisions. These programs check the new finite arguments. They do not verify a candidate encoder or decide existence for arbitrary complex subspaces.
