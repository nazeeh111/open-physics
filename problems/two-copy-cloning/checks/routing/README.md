# Two matrix checks for one unrestricted mixed response

These files accompany *Two-copy quantum cloning with one unrestricted mixed response*. They bound the uniform score when the players use the specified insertion maps at 01. At 10 both may use arbitrary local responses. The result is a restricted optimum.

Run from the two-copy-cloning directory.

```sh
python3 -IB checks/routing/check.py
node checks/routing/replay.mjs
python3 -IB checks/routing/physical.py
```

The first two commands are independent exact calculations. The third tests the formulas on complex inputs. It requires NumPy and takes longer on large examples. The main verifier needs only Python 3.10 or later and the standard library.

## What to compare

* Each file has 588 rows. The counts in the four groups are 484, 27, 41 and 36.
* For each table the two real symmetric matrices have orders 272 and 305. Each has three specified independent null vectors. After deleting three coordinates the orders are 269 and 302.
* [The Python verifier](check.py) checks the null products over the cubic field. It bounds the rounding error by row sums and uses fraction-free elimination on the rounded integer matrices with an extra subtraction from their diagonals. The largest connected component has order 40. It also changes the coefficient at each key $(k,0,0,0)$ by 100, one at a time in memory. The kernel test must reject each of the eight changes.
* [The Node.js verifier](replay.mjs) builds the forms independently using scaled integer triples. It checks each kernel exactly and eliminates coordinates in reverse order using outward-rounded intervals with denominator $2^{160}$. It uses no component partition and no rounded integer matrix from the first calculation.
* [The numerical test](physical.py) compares the pulled-back matrices with both Bell contractions and the change of the fourth label in 24 examples. It includes four equality examples. Twelve violations of the error conditions must be detected. A violation of a sufficient condition says nothing by itself about the sign of the score difference.

## Reading the tables

Each line gives eight decimal integers $(k,a,b,c,X,Y,Z,d)$. The first four select a correction as defined in the paper. The last four give its multiplier $(X+Yt+Zt^2)/d$, where $0.38<t<0.39$ and $t^3-17t^2-4t+4=0$. All indices start at zero.

| Table | Cost on the original fourth-label rows | Cost on the old positions of the linear term | Cost on its new positions |
| --- | ---: | ---: | ---: |
| [Total displacement](total.txt) | $81/800$ | $1/18$ | $1/18$ |
| [Separate displacements](split.txt) | $19/160$ | $1/360$ | $9/125$ |

These are coefficients of squared norms. The first test permits a total displacement of $3/40$ times the original fourth-label norm. The second can be stronger when little changes at the old positions. Neither verifier assumes a bound on the size of the private registers.
