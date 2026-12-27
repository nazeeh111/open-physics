# Verification guide for Product probabilities in a seven-qubit qutrit code

The main file is `probability.tex`. In the extracted archive these instructions are in `anc/checks`. In the repository use the `probability/checks` directory. Run both commands from the directory containing this guide.

```sh
python3 -IB run.py
python3 -IB verify.py
```

Use Python 3.11 or newer and a C++17 compiler with the population count builtin and `-ftrapv`, such as Clang. Set `CXX` to the compiler executable if needed. The programs use only the Python standard library. They create the C++ executables in temporary directories. No saved binaries, numerical libraries, optimizer, network access or random seeds are needed.

## What to verify

The input to the probability calculations is a hypothetical complex code of dimension three satisfying the 210 scalar compressions. The estimate for a pure code uses the near-equality argument in the paper. A solution of the integer identities alone need not define a code. Neither command certifies an encoder or proves infeasibility for all encoders.

### Two copies

The data files `all.json`, `spin.json` and `five.json` specify the three calculations in the section on integer bounds from two copies. Their hypotheses respectively allow arbitrary means, require purity with vanishing one-site spin overlaps, and require purity with a product probability at least one eighth minus one billionth. An integer mask stores the first site in its least significant bit. Block 0 is the line selected by the closest product, and block 1 is the remaining plane. The objective in the last file is the negative total mass of the plane at weight five. Only the first two files have objective equal to the product probability.

`overlap.py` builds the 779 coordinates by counting columns. The file gives `scale` and `upper` for the integers called D and q. Each item of `identities` has a label and a signed multiplier. The label convention is as follows.

| Label | Meaning |
| --- | --- |
| `kl,a,b,m,i,j,x,z` | Entry x,z of the matrix-unit compression relation |
| `m,a,b,m,i,j,x,z` | Corresponding trace relation, scaled by 2 to the power m in the pure cases |
| `spin,a,b,f,g,x` | Signed permutation row with displacement f,g |
| `diag,a,x` | Trace of the plane times the weight difference operator, multiplied by a diagonal entry of block a |
| `comp,x` | Diagonal entry of the plane compression of that operator |

The weight difference operator is the weight-two projector minus three times the weight-six projector. The last two rows have explicit error budgets. Each item of `positive` is a label, a coefficient list and a nonnegative multiplier.

| Label | Meaning |
| --- | --- |
| `prod,flip,m,d,k,a,b` | Product of blocks a and b, conjugating the second if flip is true |
| `vec,m,d,k` | Outer product of the two vectorized projections in a direct sum |
| `red,m,d,k` | Twice the plane tensored with its conjugate, minus the outer product of the vectorized plane |
| `max,a,i,j,r` | Scalar maximum comparison using weights i,j and overlap r |
| `trace1,a,i` | First-layer trace comparison at weight i |

For matrix tests each coefficient is indexed by a layer, with a second index for the direct sum in `vec`. The paper describes the signed vectors. The scalar tests have empty lists. Exact rational upper bounds on the 779 coordinates and the two extra rows are applied individually for `five`. Both signs of each residual are allowed. The separate bounds on the scaled constant and errors are checked in `overlap.py`.

The second calculation in `../audit/slots.py` expands actual vectors on pairs of strings. It tests local charges by base-three addition and enumerates the allowed permutations of the four slots. It computes the sizes appearing in the Cauchy–Schwarz bounds as multinomial coefficients. It checks the two earlier residual sums and the three strict inequalities on the objectives.

### Four copies

In `fourth.json`, `bits` denotes the exponent in the denominator, `norm` is the signed normalization multiplier, and `eq` holds the coefficients for the primitive equations. A square consists of a zero-based block number, an integer vector and a nonnegative multiplier. `lower` denotes the resulting lower numerator for **minus** the fourth trace in the exact case. The paper gives the additional error estimates needed in the near case.

The generator `fourth.cpp` orders triple masks as integers. For each number r of conjugate factors from 0 to 2, traverse all four-tuples in lexicographic order, sorting each of the two parts internally. Form the seven counts of unconjugated occurrences minus conjugated occurrences, adding r to each count. Keep nondecreasing count profiles. Each block consists of all tuples with one such profile. The blocks are ordered first by r and then by the base-eight integer of the profile with the first site in the units place. The monomials within a block retain their original lexicographic ordering.

To name the 589 coordinates, take r equal to zero and visit the ordered pairs of tuples within each block with the first tuple at most the second. Identify the two possible orders, sort each tuple, and assign the next index only on meeting a new class under permutations preserving the profile. For each nonzero primitive equation take the sparse list of index and coefficient pairs in increasing index order. The list begins with a positive coefficient. Distinct lists are ordered lexicographically. The implementation generates the equations it needs. No claim of exhaustion of all valid equations or positive forms is required.

The independent calculation in `../audit/fourth.py` and `../audit/expand.cpp` reads the monomial lists directly from `../audit/basis.txt`. Its first two sections contain the numbers 589 and 756 followed by that many lines. A moment line gives eight triple masks. An equation line starts with a pair mask for the pair relation or zero for the exchange of sites one and two, followed by six triple masks. The remaining lines give the block number, r, length and consecutive groups of four masks. Both paths check the bound on the sum of the absolute equation multipliers. Both must give the exact residual sum 2563162127246772345717.

### Tests on states and damaged inputs

`family.py` evaluates the two-phase family by Laurent arithmetic. The independent `../audit/grid.py` checks its 3,024 reduced matrix entries and 189 kernel rows across the interpolation grid. The phases are independent. The family supplies individual states with maximally mixed pairs.

`../audit/identities.py` evaluates the two matrix identities and all three kinds of transitions on two complex arrays with Gaussian integer entries. It also checks the spin and weight-enumerator coefficients and runs the identity and all 210 Pauli tests for the two-dimensional Steane code. Finally, `run.py` must reject 12 damaged inputs or invalid assumptions, including a negative square weight and a displaced spin equation introduced under purity alone.
