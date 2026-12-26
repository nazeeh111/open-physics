# Verifying the support obstruction

Use Python 3.11 or newer and a C++17 compiler with population count and trailing zero builtins. The independent count also needs unsigned 128-bit integers. The checked build used Apple Clang 21. The Python code uses only the standard library. In the archive this directory is `anc/checks`. The same commands work from the repository's `checks` directory.

```sh
python3 -IB run.py
python3 -IB verify.py
```

Set `CXX` to the compiler executable if necessary. All compilations go to temporary directories. No solver, network or random seeds are needed.

## Main calculation

`run.py` builds `layers.cpp`. Starting with a singleton, the program extends each separated set by every allowed new string. It chooses a representative by comparing ordered closest pairs and then relabeling the sites. The driver checks all layer sizes and the final identification with the Hamming code.

`rows.py` acts on the resulting supports. For the two unknown companion vectors it applies the affine span and two-bit tests, then uses scalar compression and transition rows to remove coordinates. The rank inequality uses the computed rank of the eight affine functions on the original support. It can be less than eight. Decisions use exact integers and fractions.

The 1,329 supports of sizes one through fifteen yield 1,316 dimension exclusions, eight missing cells, four isolated coordinates and one exceptional class. For that class the program verifies the residual set, the two-dimensional kernel, the linking row and the final one-bit rank.

## Independent calculations

`verify.py` runs four separate checks. The supplied list in `../audit/sets.txt` uses decimal strings, one support per line, with the least significant bit first in the site indexing. The list is input to the checks and need not be trusted.

* `count.cpp` enumerates all separated sets containing zero without taking representatives. It also computes the number of translates and permutations containing zero for each listed set by sorting column sizes and resolving ties. It rejects duplicates up to equivalence. The totals agree at all sixteen sizes and sum to 27,875,295.
* `signed.py` checks the linear arguments again using signed Pauli shifts and a descending pivot order. It can exclude a configuration earlier. Its counts are 1,321 dimension exclusions, five missing cells, two isolated coordinates and the same exceptional class.
* `hamming.py` computes the Hamming code by a syndrome test. It checks the character sets, compares the signed terms of all 84 oriented identities and checks the two Steane columns at the identity and all 210 Pauli errors. The logarithm and orthogonality arguments are given in the article.
* `check.py` independently recovers the perfect supports from triples. It checks complex examples with unequal magnitudes, including exact cancellations in the two-bit equations, and tests the equality case of the orthogonality argument.

The driver also rejects a repeated orbit and an incomplete list. A successful run of the two commands checks the finite assertions of the proof. The paper supplies the implications of these calculations for arbitrary complex coefficients. The result assumes only that one word has separated support in one local product basis. It leaves the unrestricted qutrit problem open.
