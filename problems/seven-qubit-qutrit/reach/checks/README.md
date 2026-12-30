# Exact local changes of basis

The two programs here use only Python 3.10 or later and its standard library. Run from the folder containing both `checks` and `audit`, or from `anc` in the source archive.

## Test a state

~~~sh
python3 -IB checks/classify.py --example F1111 |
  python3 -IB checks/classify.py -
~~~

This example has four different lines at the hub. Errors on at most two sites reach 28 of 32 dimensions. The canonical fourth coordinate is $-1-i$.

For a witness, add `--json`. Pipe the result to the independent checker.

~~~sh
python3 -IB checks/classify.py --example F1111 |
  python3 -IB checks/classify.py - --json |
  python3 -IB audit/verify.py -
~~~

The checker should print `Verified F1111 on 5 qubits. All 32 amplitudes match.` It requires a positive classification. When checking someone else's result, give the verifier your own copy of the input as its second argument.

~~~sh
python3 -IB checks/classify.py word.json --json |
  python3 -IB audit/verify.py - word.json
~~~

The checker parses the original again, clears denominators, checks that every local map is invertible, expands the tensor product and compares every coefficient. On five qubits it also uses matrix units to recompute the error span and cofactors to test pair annihilators. It does not import the classifier.

## Your input

Use exactly one sparse column. The first printed bit is site zero. Omitted entries are zero. For example, this is the form `S`.

~~~json
{"columns":[{"11000":1,"00100":1,"00010":1,"00001":1}]}
~~~

Use ASCII digits. A coefficient is an integer, a quoted rational such as `"-7/5"`, or a pair of these giving real and imaginary parts. For example, `[2,"-1/3"]` means $2-i/3$. Skip any common normalizing square root. A degree of freedom in the local maps absorbs an overall nonzero scalar.

A dense matrix with one column is also accepted, either directly or inside `{"rows": ...}`. **The least significant bit of the row index is site zero.** In particular a sparse word `10000` is dense row 1, counting from zero. The syntax agrees with the one-column case of the companion solver in this project.

## Scope

On five qubits the program computes the dimension $d_2$ of the span of the original state and all 105 one- and two-site Pauli images. It detects factorizations and classifies every genuinely entangled input with $d_2\le28$. For other lengths from 3 through 10 it tests only equivalence to the W state.

| Example | $d_2$ | Structure |
| --- | ---: | --- |
| `W` | 26 | Sum of the five single excitations |
| `F22` | 27 | Two pairs of proportional hub vectors |
| `S` | 28 | A double excitation on one pair plus a single excitation on the other three sites |
| `D` | 28 | A single excitation on one pair plus two excitations on the other three sites |
| `F211` | 28 | Three hub lines, one of them repeated |
| `F1111` | 28 | Four distinct hub lines |

Each name is accepted after `--example`. A hub state has four leaves with one excitation among them. Its position specifies a two-component vector on the fifth qubit. Scaling a vector leaves its line unchanged. In `F1111` one can take the four columns to be $(1,0),(0,1),(1,1),(1,\lambda)$, with $\lambda\ne0,1$. The program uses the smallest ordered pair of real and imaginary parts over the possible orderings of the four lines.

The classification concerns invertible complex changes at each site and permutations. These changes can be nonunitary. Membership in one of these classes alone gives no error-correcting code.

## Compare two states

~~~sh
python3 -IB checks/classify.py first.json --compare second.json
python3 -IB checks/classify.py first.json --compare second.json --json |
  python3 -IB audit/verify.py - first.json second.json
~~~

The second pipeline requires two positive normal forms. For classified inputs, identical canonical forms show that a composition of the first transformation with the inverse of the second carries the first input to the second. Different forms prove inequivalence by the classification. Outside the stated classes the classifier still recognizes identical inputs and can find differences in ranks, but `unresolved` makes no equivalence claim.

## Reading the witness

* `input` is the original vector in sparse coordinates. To bind it to your own vector, pass the original separately to the verifier.
* `input_site_for_output[j]` is the old site to put at new site $j$. After that permutation apply `local_maps[j]`, a two-by-two matrix in row order. Each entry is a pair of rational strings. The resulting vector is exactly the representative, including its overall scalar.
* `pair_ranks` lists the ten ranks in lexicographic order of site pairs. `entangled_annihilators` counts the rank-three pairs for which the unique annihilating row, up to scalar, has a two-by-two coefficient matrix of rank two.
* `parameter` is the fourth coordinate for four distinct lines and `null` for the other classified forms.

## Reproduce the checks

~~~sh
python3 -IB checks/controls.py --permutations
python3 -IB audit/identities.py
python3 -IB audit/slices.py
~~~

The first exercises all six classes with nonunitary complex matrices, dense and sparse rational input, comparison cases, 22 deliberately invalid controls and all 720 permutations of the six examples. Omit `--permutations` for the shorter test. The second checks the five-site trilinear identity on all 32,768 ordered triples of basis vectors, both Pauli channel expansions, the scalar bound and fixed-size examples of the inclusion formulas. The last command compares the full slice equations as bilinear forms with the 106 Pauli tests. It checks an example that would cross the classification threshold if the nine single-site terms on the triple were lost. These checks require no input files, temporary certificates or external packages.
