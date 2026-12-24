# Integer replay

Use Python 3.11 or later in the directory containing this file. No numerical packages or network connections are needed for the main checks.

~~~sh
python3 -IB run.py
~~~

The four three-copy calculations use 1,133 moments. Each uses 427 signed equations and 1,314 nonnegative terms. The program also tries omitting one equation from each calculation and checks that the resulting error bound would fail.

The four-copy calculation for a common five-site parity has 23,637 signed coordinates, 50,479 equations and 20,034 test directions. It is the longest step. The program reports progress by logical form. The compressed repository file five.json.gz and the archive member five.json encode the same bytes after decompression. The checker reports the selected file and the SHA-256 of its bytes and decoded JSON. It requires exactly one of the two files.

The pure-code conclusion needs the four-copy calculation. The small nonzero impurity bound also needs impurity.py, which run.py executes last. That check uses the same certificate. It restores the omitted parity completions and evaluates an exact squared norm. All conclusions also use the derivations in the paper. The global bounds on single-site means and on the second moment, and the previous exclusions of other pointwise symmetries, are cited inputs.

## Separate expansions

Run the following commands from this directory.

~~~sh
python3 -IB ../audit/controls.py
python3 -IB ../audit/compare.py
python3 -IB ../audit/restriction.py
python3 -IB ../audit/direct.py
~~~

The first tests the sign conventions, the scalar arguments and the role of the odd number of sites. The second expands the three-copy vectors in components and compares each coefficient. The third verifies the restriction to equal parities and takes Walsh transforms over both parities to check the support in the fourth slot. The last invokes a C++17 compiler named c++ and requires signed 128-bit integers and checked overflow built-ins, available in Clang and GCC. It evaluates all signed terms on four copies using a second expansion in row and column words. It compares the equations in order with the Python generator, then checks the hash of the integer numerator and weight pairs against the Python calculation. Its logical projection check uses the Python routine. The main check works with unbounded integers and is independent of this optional compiled replay.

The calculations establish necessary conditions. They do not verify an encoder or decide existence.
