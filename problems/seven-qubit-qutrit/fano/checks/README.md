# Exact checks and examples

Use Python 3.10 or later. Everything runs locally with the standard library. The working directory below contains `audit`, `checks` and the two independent implementations. In the source archive it is `anc`. The checks and examples write no files. Use `-IB` for isolated execution without a bytecode cache.

## Start with a word and see an actual completion

The following example starts from one seven-qubit word with non-real amplitudes. It constructs an orthogonal second column and immediately checks all 21 two-qubit erasures. The shell passes the result between the two programs.

~~~sh
python3 -IB checks/examples.py axis | python3 -IB checks/family.py - -K 2 --json | python3 -IB audit/witness.py - -K 2 -d 3
~~~

Expected output

~~~text
Verified by erasure. Qubits 7, dimension 2, distance at least 3, subsets 21.
~~~

For a summary instead, omit `--json` and the last pipe. Keep the default target dimension of three to ask the original seven-qubit question about the supplied input. To check that a construction also preserves your specific input span, add your own file as the second argument to the erasure checker.

~~~sh
python3 -IB checks/family.py my-words.json -K 2 --json | python3 -IB audit/witness.py - my-words.json -K 2 -d 3
~~~

The verifier requires an affirmative result. A reported exclusion or unresolved search is outside its purpose. It calculates the actual candidate norms, orthogonality and erasure matrices from the returned vectors. It checks the original basis if that second argument is given. Pin the target and distance when checking a result received from another person.

## Input

Use a JSON object with one of the following members.

* `columns` is a list of sparse vectors. Each key is a bit string and each omitted row is zero. The first printed bit is site zero.
* `rows` is an array of rows. Row index $j$ has its least significant bit on site zero. A bare array is also accepted.

Here are two nonorthogonal generators for a four-qubit example. The second has an imaginary coefficient of $1/3$.

~~~json
{"columns":[{"0000":1,"1111":1},{"0000":1,"1111":1,"0011":[0,"1/3"],"1100":[0,"1/3"]}]}
~~~

Each entry may be a real number or a pair `[real, imaginary]`. Components are integers or quoted rational numbers such as `"-2/3"`. Do not supply decimal approximations. Each column can be scaled independently. A normalized column with a common square root in its denominator can be supplied without that denominator. The program clears denominators and removes the common positive integer factor from each column. It rejects zero and dependent columns, repeated keys, mismatched bit lengths and floating-point input.

## Things to try

| Input from `examples.py` | Options for `family.py` | What is tested |
| --- | --- | --- |
| `small` | `-d 2 -K 3` | Adds a third state to the four-qubit example above. |
| `steane` | `-K 2` | Finds equal probabilities on eight separated rows. |
| `steane` | `-K 3` | Diagonal selectors rule out two additional states. |
| `axis` | `-K 2` | Solves a two-dimensional residual space using an exact square root. |
| `rotated` | `-K 2` | A complex superposition leaves exactly one orthogonal direction. |
| `off-circle` | `-K 2` | The remaining linear equations on the density are inconsistent. |
| `plane` | `-K 3` | The two-dimensional input passes all 210 tests. No orthogonal direction remains. |
| `plane` | `-K 3 -p 17 -e 4 --lift-only` | Degree four gives rank 628 and at most six extra null directions. |
| `four` | `-K 2 -e 5` | A binary rank of 7168 rules out every nonzero superposition, even after local filtering. |

For example, test a four-dimensional span without searching over any amplitudes.

~~~sh
python3 -IB checks/examples.py four | python3 -IB checks/family.py - -K 2 -e 5
~~~

## Interpreting the output

The input span and an individual word from that span are different questions.

* **Fixed tests** use the exact relation $V^\dagger E V=r_E V^\dagger V$. A nonscalar compression excludes a code containing the entire span. A one-word input always passes the fixed tests.
* **Family** asks whether some complex superposition could occur. A rank over a finite field gives a lower bound for the complex rank. A small enough defect proves an exclusion or an upper bound on how many lines could work. Inconclusive ranks give no existence claim. Independent invertible one-site filters preserve the dimension test. A joint change of basis among generators can improve a modular calculation if its reduction was singular.
* **Extension** asks for a code of dimension **at least** `-K` that contains every input word. If the input is already a valid span with more than `-K` independent generators, the verifier retains the whole span and reports its actual dimension. The linear complement test is followed where applicable by exact scalar compression tests, a two-direction density calculation or a nonnegative feasibility test for mutually separated directions. Only sufficient tests are used for an exclusion. An unresolved result leaves nonlinear equations.

The options `-d`, `-K`, `-e`, `-p` specify minimum distance, minimum target dimension, lift degree and prime respectively. Defaults are 3, 3, 1, 2. The odd prime must be 1 modulo 4, at most 65537. Use `--lift-only` to skip the fixed-span complement search. By default the matrix dimensions are limited to 9000 each. Raising `--limit` can use substantial memory, especially for odd primes. A much smaller prime or degree can be useful on a laptop. The tool reports exact results for the inputs it evaluates and makes no numerical approximation to a supplied word.

## Exact vector conventions in the JSON report

In `fixed`, the Gram matrix and the entries of failing compressions are Gaussian integer pairs for the rescaled original columns. Passing scalar means are rational strings. `orthogonal_frame` contains orthogonal generators divided, for interpretation, by the positive square root of their stated squared norms. It appears only for a valid input span. The output may contain one of the following additional fields under `extension`.

* `added_basis` uses the same convention as the frame.
* `added_vector` denotes $C+\sqrt{s}D$, where `constant` is $C$, `radical` is $D$ and `radicand` is $s$. Normalize by the square root of $n_0+\sqrt{s}\,n_1$, with `squared_norm` equal to $[n_0,n_1]$.
* `added_superposition` denotes the **sum** of the given vectors times the positive square roots of their respective squared coefficients. It is already normalized.

## Reproduce the paper

~~~sh
python3 -IB checks/orbit.py
python3 -IB audit/dual.py
python3 -IB checks/collective.py
python3 -IB audit/spin.py
python3 -IB audit/packed.py
python3 -IB checks/controls.py
~~~

The first calculation uses sparse integer elimination. The second constructs the probes using real Pauli masks and checks complementary dual spaces with 68 and 38 independent vectors, respectively. Their 816 and 912 pairings with the proposed target columns must all vanish. The spin programs work on 128 rows and on eight weight coordinates. The binary rank check builds the transpose using a different local basis. The last command exercises accepted and rejected examples, including nonzero scalar means and changes to a witness, and independently verifies each successful construction.
