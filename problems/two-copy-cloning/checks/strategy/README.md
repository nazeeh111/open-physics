# Test a new cloning strategy exactly

Supply the players’ channels. The program optimizes over **every initial state on those input spaces**, including every referee marginal. It returns a state and a polynomial that can be checked by a second computation. It can also just score a state you already have.

The global optimization over channels and dimensions is still open. For the current unrestricted bounds, see the [problem page](../../README.md).

## Try it

Run from `problems/two-copy-cloning` with ordinary Python 3.10 or later. The program uses the standard library and writes no working files.

```sh
python3 -IB checks/strategy solve checks/strategy/cubic.json --digits 22
python3 -IB checks/strategy solve checks/strategy/mixed.json --threshold 1/4 --json |
  python3 -IB checks/strategy verify checks/strategy/mixed.json -
python3 -IB checks/strategy score checks/strategy/mixed.json checks/strategy/state.json --threshold 4/45
```

| Input | Result |
| --- | --- |
| [Three-cycle responses](cubic.json) | Exact equality to the largest root of $t^3-14t^2+47t-26$ divided by 16 |
| [Complex channels on dimensions 3 and 2](mixed.json) | The best probability lies strictly between 0.293502027583 and 0.293502027584 |
| The same channels with [this mixed state](state.json) | Exactly 4/45 |

**Test a proposed bound.** Use `--threshold cubic` (default), a fraction such as `9/16`, or a decimal such as `0.5748151562056304678896`. Comparisons are exact even when the displayed digits cannot distinguish the numbers. The following pipe constructs a state strictly beating this decimal and sends it through both players’ channels.

```sh
python3 -IB checks/strategy solve checks/strategy/cubic.json --digits 5 \
  --threshold 0.5748151562056304678896 --json |
  python3 -IB checks/strategy score checks/strategy/cubic.json - \
    --threshold 0.5748151562056304678896 --digits 23
```

Use `-` in place of one file to read standard input. A successful `verify` checks the reported characteristic polynomial, threshold, interval and witness against the supplied channels. A `score` command on a report uses only the state and compares against the threshold passed to that command. Malformed inputs and failed checks exit with an error.

## Enter a pair of channels

Start from [mixed.json](mixed.json). The top-level keys are `alice` and `bob`. Give each player a channel for each two-bit question. You may omit Alice’s `11` and Bob’s `00`, where both their outputs are discarded. If supplied, they too must be valid channels on that player’s input. Each player has a single input dimension, inferred from the columns. The two players can have different dimensions.

For each question choose either representation.

* **Route.** Give one distinct nonnegative integer per input basis vector. The code $4e+y$ sends that input to output $y$ and environment $e$. For example, `{"route":[0,3,4]}` sends the three inputs to $(00,0),(11,0),(00,1)$. Routes act **forward**.
* **Kraus matrices.** Give `{"scale":d,"kraus":[...]}` with positive integer $d$. Each matrix has four rows ordered 00, 01, 10, 11, most significant bit first. A cell is an integer or a pair `[real,imaginary]` of integers. The actual Kraus operators are the matrices divided by $\sqrt d$. The program checks $\sum K^*K=dI$ on the entered matrices. No floating-point rounding or normalization of invalid channels is attempted.

Channels may couple the two qubits. The basis convention, the direction of the response, and the question received by Bob all matter. For example, [the cubic input](cubic.json) uses the three-cycle in [strategies.py](../strategies.py) with the inverse lookup converted to a forward map, and Bob’s two mixed responses exchanged.

## Enter a state

Use a list of nonempty vectors. Each vector lists its nonzero coordinates as

```text
[referee, Alice input, Bob input, real part, imaginary part]
```

Indices start at zero. The referee codes 0, 1, 2, 3 mean 00, 01, 10, 11. Each part is an integer or a triple $[a,b,c]$ representing $a+b\tau+c\tau^2$, where $\tau$ is the root above in $(9,10)$. Omitted coordinates are zero. The state is $\sum_k |v_k\rangle\langle v_k|$ divided by its trace. One vector gives a pure state. The relative squared norms set the mixture weights. A zero total trace is rejected.

## Read the certificate

`solve --json` emits the following quantities. The `scale` here refers to the full game.

| Field | Meaning |
| --- | --- |
| `dimensions` | Alice’s and Bob’s input dimensions |
| `scale` | $16D$, where $D$ clears the products of the two channel denominators at each tested question |
| `factors` | Monic integer coefficient lists, highest power first. Their product is the characteristic polynomial of the scaled effect $G$ |
| `threshold`, `relation` | The requested comparison and its result for the **best** state |
| `digits`, `interval` | Integer endpoints in units of $10^{-\mathrm{digits}}$. Equal endpoints mean equality, distinct ones are strict |
| `state` | One input achieving the same comparison and lying in the reported interval |

The largest root of the product divided by `scale` is the exact fixed-channel optimum. A strict witness need only achieve the stated comparison and interval. At a tied threshold the state attains the optimum. The separate `score --json` command reports the probability as the ratio of two cubic triples.

## Why it works

For question $x$, let $L_x$ be the matrix of the paired Bell contractions after the two Kraus maps. Keep all environment labels and unused bits in its row index. Omit the factor $1/2$ from the two normalized Bell bras. Squaring and averaging gives

$$
 G=D\sum_x L_x^*L_x,\qquad
 \Pr[\mathrm{win}]=\frac{\operatorname{tr}(G\rho)}{16D}
$$

for a normalized state $\rho$. This accounts for both the Bell normalization and the question distribution. The spectral theorem gives the largest-root formula.

1. [The optimizer](optimize.py) pulls individual matrix units back through each channel, takes tensor products and splits the resulting Hermitian matrix into connected components. To add a border $(v,a)$ to $B$, multiply $\det(zI-B)$ by $z-a-v^*(zI-B)^{-1}v$. The polynomial part of its expansion at infinity uses only the integer moments $v^*B^jv$ up to $j=\dim B-1$. This gives all leading characteristic polynomials without dividing by a pivot.
2. A monic real-rooted polynomial $p$ has all roots at most $q$ precisely when every coefficient of $p(q+z)$ is nonnegative. One direction follows by multiplication, the other by strict positivity for $z>0$. The constant coefficient then detects equality. The optimizer tests derivative signs and bisects in decimal units. [The arithmetic](exact.py) reduces every cubic expression to degree two. The defining cubic has no root modulo 3. For a nonzero reduced expression, bisection in $(9,10)$ therefore eventually determines the sign.
3. To exhibit a state, choose the first leading submatrix $A$ in a winning component that reaches the desired equality or strict lower bound. The previous submatrix misses it. Interlacing makes the top eigenvalue $r$ simple and its eigenvector has nonzero last coordinate. For $p=\det(zI-A)$, apply the polynomial
   $$
   \frac{p(z)-p(u)}{z-u}
   $$
   at $A$ to the last coordinate vector. At $u=r$ the result is a nonzero multiple of the top eigenvector. For a strict comparison use rational upper endpoints converging to $r$. The normalized score converges to the top score of this submatrix, so the forward test eventually passes. Pad by zeros in all other coordinates.
4. [The verifier](replay.py) rebuilds $G$ by [forward contraction](forward.py). Starting with coordinate vectors, it computes the traces of all powers needed for Newton’s identities. These determine the entire monic characteristic polynomial, including multiplicities. The verifier expands shifted coefficients directly and sends the reported state through the actual channels. The two paths share input validation, scalar arithmetic and the split into components.

Compute time grows quickly with the largest connected component. With $m$ coordinates in a dense component, the border and trace algorithms use $O(m^4)$ arithmetic operations before root comparisons. Integer sizes also grow. Very large reports can reach Python’s integer-to-decimal limit. This tool is intended for explicit finite strategies.

## Tests and credit

Run `python3 -B checks/strategy/test_strategy.py`. The tests include repeated top eigenvalues, both sides of a 22-place cutoff, non-square channels built from complex reflections, a separate density-matrix example, general Hermitian matrices, and rejected alterations of channels, states and reports.

The game and original two-copy bounds are due to [Naig and Fenner](https://arxiv.org/abs/2608.00930) building on [Colisson Palais, Escolà-Farràs and Speelman](https://doi.org/10.4230/LIPIcs.TQC.2025.2). See [prior work](../../PRIOR.md) for the three-cycle and the contributions of skippyssk, Peng, Xiang and Patel. The two-vector regression comes from the independent example in [channels.py](../channels.py). An independent Codex review supplied the one-dimensional complex example with optimum $(3+\sqrt{5})/32$ and the conjugated-state control.
