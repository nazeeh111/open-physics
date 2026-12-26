# Checking the transversal group bound

Run the following from this directory with Python 3.11 or later.

```sh
python3 -I -B run.py
python3 -I -B negative.py
```

No optimizer or network access is needed. The checks use only the standard library. The repository stores each certificate as a gzip file. The source archive stores the same JSON bytes uncompressed under `anc/checks`. The runner requires exactly one version per table and checks the digest of the uncompressed data.

For a second computation, run `python3 -I -B run.py --direct`. This also requires a C++17 compiler with 128-bit integers and the overflow builtins supported by Clang and GCC. Set `CXX` to the compiler executable if needed. The driver compiles `../audit/expand.cpp` in a temporary directory. It expands both triangles of every matrix, generates symmetry images explicitly, and accumulates signed decimal limbs. The primary calculation sorts site labels and uses Python integers. The driver compares all signed residual coefficients after matching the representatives. Either a sign error or a difference of one in any coefficient fails this comparison.

## Input conventions

Bit zero is the first site. A number denotes a bit mask. Rows and columns inside a matrix unit have zero bits outside the mask. The operator acts as the identity elsewhere. The projector is unnormalized and has trace three. A subscript on the projector denotes its sector unless it is a pair of row and column indices.

### Two copies

`screen.py` checks the order-four reduction with rational arithmetic. The order-three list is derived in the manuscript. `run.py` verifies coverage of both lists.

Each object in `pairs.json` gives the order, the number `m` of coefficients one, the sorted triple `b` and the positive denominator `den`. The other physical coefficients are zero at order three and two at order four.

* A linear term is `[[mask,i,j,x,z,type],weight]`. Type `K` is the entry of three times PEP minus tr(PE) times P. A number c is the entry of P times the sector trace difference 3 tr(P_c E) minus k_c tr(PE).
* A nonnegative term is `[[type,vector],weight]`. Each vector entry is `[x,z,value]`. Types zero through three are the four two-copy tests in the order displayed in the paper. Type three restricts both indices to the same sector.
* The constant expression is `den` times the square of the trace of P. The resulting two-copy coefficients all vanish.

### Three copies at order three

`third.json` contributes `constant` times the cube of the all-zero diagonal entry. Each row is `[label,weight]`.

* `[type,k,i,j,x,z,r,s]` uses the first k sites. Types `K` and `T` lift the main and charge-zero trace equations by multiplying them by the entry P[r,s]. Type `P` with k zero uses 18 P[0,0] minus tr(P_0), multiplied by P[x,z] P[r,s].
* `[type,a,b,c,d,e,f]` represents P[a,d] P[b,e] P[c,f]. For `det` take the alternating sum over permutations of the last triple. For `diag` and `hole` one extra index selects a factor, numbered from zero. The former subtracts the product with that diagonal factor complemented. The latter uses the zero between complementary strings of the two-dimensional sector.
* Each test is `[type,vector,weight]` with integer entries `[x,y,z,value]`. In the order of the manuscript the four types are `o`, `t`, `v`, `r`. The last is restricted to charges two in positions one and three.

The sum of the absolute residual coefficients is 18,887,742. Multiplication by 5,832 gives a number strictly below the constant.

### Three copies at order four

`fourth.json` contributes `constant` times the cube of the trace of the charge-zero projector. A row is `[label,weight]`, with the label a space-separated string `type mask i j x z r s`. Type `K` has the preceding meaning. Types `A` and `B` take the trace in sector one or three respectively minus the trace in sector zero, times P[x,z] P[r,s].

Each group is `[bit,triples,weights]`. For each vector in `weights` take the square of the absolute value of the indicated linear combination of amplitude products. The bit conjugates the last amplitude when set. Reorder factors by charge to convert each surviving term to an entry of the projector tensor cube. The sum of squares of the signed residuals is 2,125,572,036,592,917,380,548. Multiplying by 27 gives a number strictly below the square of the constant.

The case tests assume the cited bounds for an arbitrary code. They exclude specific physical gates. They cannot decide existence in the absence of such gates.
