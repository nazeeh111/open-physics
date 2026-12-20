# Exact synthesis and certificate replay

The input consists of an integer signal count `n`, a variable count `m` and a sparse Laurent polynomial `P`. The program enumerates **all realizable complements up to multiplication by a constant of modulus one**, with one exact circuit per class. A negative answer can be replayed. The finite algorithm is intended for small instances. Splitting fields and the number of complements can both be large.

## Run

Use Python 3.10 or later in a separate environment with the 64-bit `python-flint==0.9.0` wheel. The tested system used Python 3.12 on Apple silicon with FLINT 3.6.0. The small `ctypes` binding in [algebraic.py](algebraic.py) targets FLINT 3.6.x, including its squarefree algebraic root routine. It also looks for the Linux wheel's bundled library. That platform has not been tested here.

```sh
python3 -m pip install --only-binary=:all: -r requirements.txt
python3 -B solve.py examples/two.json two-answer.json --checkpoint two-work
python3 -B verify.py examples/two.json two-answer.json
python3 -B solve.py examples/nemeth.json negative.json
python3 -B verify.py examples/nemeth.json negative.json
python3 -B verify.py examples/nemeth.json proofs/nemeth-raw.json
```

The first target has two classes, one for each signal order. The second target has two candidate classes. Both fail the first face test. `--raw` factors the shifted residual in the original signals. The default uses their squares to shrink the degrees. Prime factors can change under this substitution. The two modes check irreducibility in their respective variables.

Use a separate checkpoint directory for each input and mode. Repeating a command with its output present verifies the saved answer before returning. When only a checkpoint is present, the solver validates the request, checks the saved prime factorization, replays completed classes and continues with the missing classes. An unfinished factorization or class is recomputed. Completed JSON files are installed exclusively using a hard link on the same filesystem. Use a single writer. An exception, an invalid certificate, a timeout or lack of memory gives **no mathematical verdict**. A successful process can return either `yes` or `no`.

## Data format

For example [two.json](examples/two.json) is the following input.

```json
{"m":2,"n":2,"P":[
  [[1,1],"3/10"],[[-1,-1],"3/10"],
  [[1,-1],{"re":"0","im":"2/5"}],[[-1,1],{"re":"0","im":"2/5"}]
]}
```

* Supply exactly the three fields above. Use `m >= 2` and `n >= 0`. An entry of `P` pairs a vector of `m` integer exponents with one nonzero coefficient. Each exponent vector occurs once. The empty list is zero.
* Use integer values or rational strings such as `"-7/13"`. For a Gaussian rational use `{"re":"3/5","im":"4/5"}`. JSON floating point numbers and duplicate fields are rejected.
* Every complex algebraic number can be given as `{"poly":[1,0,1],"index":1}`, with the polynomial and index chosen for that number. The polynomial has integer coefficients in ascending order, positive degree, nonzero leading coefficient and distinct roots. Sort by increasing real part and then increasing imaginary part, starting at index 0. This example denotes $i$. Also allowed are `{"sqrt":x}` for the principal square root of a scalar and `{"mul":[x,y]}` for a nonempty product of scalars. See [phase.json](examples/phase.json).
* The `accepted` records give `Q` in the same sparse format, `order` with **one-based** signal indices and `phases` with **n + 1** exact unit complex numbers $u_j=e^{i\phi_j}$. Use $\arg(u_j)$ modulo $2\pi$ for angles. Start with $D(u_0)$ and append $A(a_{s_j})D(u_j)$ from left to right. The off-diagonal entry of $A(z)$ is $(z-z^{-1})/2$.
* For a factored residual, each element of `factors` pairs a monic polynomial and its multiplicity. Each `powers` vector selects exponents in that list. In squared mode the polynomial is $p\bar p-y^d$ for $P=a^{-d}p(a^2)$. In raw mode it is $-a^{2d}(1-PP^\star)$. Each rejected class names its first obstruction and the number of already peeled steps. Some inputs fail before factorization. Others have no eligible allocation.

## What is checked

[solve.py](solve.py) uses [factor.py](factor.py) to split multivariate polynomials absolutely, solves the reversal and conjugation equations on the multiplicities, and applies the specified-pair reduction. Before accepting a circuit it multiplies its full Laurent matrix through the independent routine in [verify.py](verify.py).

The verifier shares exact field arithmetic and JSON parsing with the solver. It imports neither the solver nor its factorizer. It checks the residual product and the dimension of the space of closed rational one-forms for every claimed prime. It enumerates conjugate splits before testing reversal, accounts for every class, replays failures in ordinary polynomial coordinates and verifies all four entries of every proposed circuit. The proof of the rank test is in Appendix A of the manuscript. The verifier certifies individual inputs subject to its code and arithmetic dependencies. The separate Lean proof uses a different finite search.

```sh
python3 -B corners.py
python3 -B minors.py
python3 -B paths.py
python3 -B tests.py --full
```

The first three checks use only the standard library. [corners.py](corners.py) checks the bidegree $(2,2)$ example of [Németh et al., equations (11)–(12)](https://arxiv.org/abs/2312.09072). [paths.py](paths.py) checks all eligible greedy removals on 5,570 words from a finite phase alphabet, including shortening and constants. [tests.py](tests.py) covers the 17 inputs, saved certificates, additional path expansions, cancellations, repeated factors, malformed data, tampering and interrupted runs. The full run includes degree five in the sharpness family. Add `--seven` for a substantially slower degree-seven stress test. Leave Python assertions enabled.

## Absolute irreducibility with integer arithmetic alone

[minors.py](minors.py) gives a short second certificate for the two factors in the negative example. It starts directly from equation (12) of Németh et al. Let $H=h/2$ in the notation of the paper. It tests both $H(x,y)$ and $H(a^2,b^2)$, so no assumption about irreducibility under substitution is needed.

For $d=\deg H$ form the map on pairs $U,V$ of total degree below $d$ given by $H(U_y-V_x)-UH_y+VH_x$. Its kernel contains the gradient. Nullity one forces absolute irreducibility by Appendix A. Order monomials by increasing exponent pairs, put the columns for $U$ first and use the row lists in the script. Omit the column of $V$ indexed by $(2k,2k-1)$ for the substitution power $k$.

| Polynomial | Full matrix | Minor size | Determinant at $i=10$ | Determinant at $i=-10$ |
| --- | --- | --- | --- | --- |
| $H(x,y)$ | 28 × 20 | 19 | 24 | 62 |
| $H(a^2,b^2)$ | 120 × 72 | 71 | 92 | 57 |

The last two columns are residues modulo 101. Both substitutions respect $i^2=-1$. They check the polynomial and its coefficient conjugate. A nonzero residue proves that the original Gaussian integer minor is nonzero, hence that the complex matrix has rank at least the minor size. The gradient gives the matching upper bound. Together with the product and face checks in [corners.py](corners.py), this certifies the example without requiring FLINT.
