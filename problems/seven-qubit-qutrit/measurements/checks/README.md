# Checking the measurement bounds

Use Python 3.11 or later and a C++17 compiler. From the project directory, or from `anc` in the extracted source, run

~~~sh
python3 -IB measurements/checks/run.py
~~~

No downloads or input data are needed. Set `CXX` to a compiler executable if `c++` is unavailable. The executable lives only in a temporary directory. The programs can also be run separately.

- `labelled.py` compiles `all.cpp`. It iterates through the 21 edge bits, builds the single-qubit shifts and their two-site sums, and tests each candidate character subspace. It fails on any misclassified exceptional graph.
- `independent.py` grows graphs by one vertex. It uses ordered partitions invariant under vertex permutations and checks the total orbit size at every step. It generates the 210 errors from bit masks, lists untested triples first and checks which diagonal characters separate them.
- `bounds.py` checks the Sidon count from an affine frame, all six-edge patterns, the four rational minima, the eight enumerator coefficients and the bounds in the Haar argument.

The four totals count the least successful character dimension, with exceptions last. Expect `1351132, 740320, 5678, 22` for labelled graphs and `578, 446, 18, 2` up to permutations. Both runs count measurement graphs. Neither searches over a discrete class of codes.

The proof uses only these finite conclusions, the stated graph-state normal form and the arguments in the article. The software does not decide whether a code exists.
