## Exact sorting for the marker family

Use this solver when the roots of one spectral factor are known and fit the marker and ordinary regions below. It assigns roots to slots of bounded or prescribed degree. The answer includes exact factors in product form, the exact minimum squared cost, and a narrow interval for its binary logarithm. Both programs use only the Python 3 standard library. They were tested with Python 3.12.16.

From the directory containing `software/` and `cases/`, run

```sh
python3 -B software/sort.py cases/ordinary/distinct.json -o answer.json --summary
python3 -B software/check_sort.py cases/ordinary/distinct.json answer.json
python3 -B software/test_sort.py
```

The first command prints a short summary on standard error. Omit `-o answer.json` to write the complete JSON certificate on standard output. The checker can also read a certificate from standard input using `-` as the second argument.

### A first example

```json
{
  "roots": [[-1, 0, 1], ["1/8", 0, 5]],
  "caps": [3, 3]
}
```

Each row is `[a, h, m]` for $m$ copies of $a+i\sqrt h$. Use integers or quoted fractions with positive denominators for the real part and **squared** imaginary part. Multiplicities are positive integers. The example has one marker at $-1$ and five ordinary roots at $1/8$. One optimal pair is

$$
F_1(x)=\frac{x+1}{2}\left(\frac{8x-1}{7}\right)^2,\qquad
F_2(x)=\left(\frac{8x-1}{7}\right)^3 .
$$

The first factor and full product have norm one on $[-1,1]$. The second factor peaks at $-1$. Thus $K=(9/7)^3$ and the exact squared cost is represented as `[["81/49", 3]]`. Increasing both caps to six lets one slot take the whole product and reduces $K$ to one.

### Input domain

Supply `roots` together with either `caps` or `degrees`. To move the markers to the right endpoint, add `"reflect": true`. Reflection changes the normalizing endpoint from $1$ to $-1$. For the following conditions first negate all real parts if reflection was requested.

- Write $n$ for the total multiplicity. All occurrences with negative real part are markers. Their total multiplicity $r$ must satisfy $1\le r\le n/6$. Write $s=n/r$.
- Each marker must have $(1+a)^2+h\le(8s)^{-2}$.
- An ordinary row has $0\le a\le1/2$, $0\le h\le1$ and squared gain $v=((1+a)^2+h)/((1-a)^2+h)\le s^{2/(s-1)}$. Equal gains and repeated sites are allowed.
- `caps` is a nonempty list of nonnegative integer upper bounds summing to at least $n$. Each cap may be at most $\lceil s\rceil$. Common caps may exceed this limit if there are at least $r$ slots.
- `degrees` is a nonempty list of nonnegative prescribed degrees summing to $n$, each at most $\lceil s\rceil$. A zero degree gives the constant factor one.

Inputs outside this domain are rejected. Rejection gives no estimate of what the cost would be for another family. If every ordinary gain exceeds one, the first common cap giving $K=1$ is $\lceil n/r\rceil$ for at least $r$ slots.

### Read a certificate

The `anchor` is the normalizing endpoint $e\in\{-1,1\}$. In `slots` a pair `[j, c]` means take $c$ copies from input row $j$, counting from zero. For the original input locations $z_j=a_j+i\sqrt{h_j}$, multiply the corresponding powers of $(x-z_j)/(e-z_j)$ in each slot. All occurrences are used exactly once. Taking the product of the squared moduli gives the normalized real target. Conjugating individual roots preserves the moduli on the real line.

The checker validates every row sum, degree, and endpoint ratio. Under the stated hypotheses, the continuous marker bound in the paper proves that the normalized full product has norm one, as does each output slot that contains a marker. For each such slot the checker verifies that its ordinary count is at most $s$ times its marker count. Every unmarked slot attains its norm at the other endpoint. Their total population `paid_count` must be $\max(0,n-\sum_{i=1}^r Q_i)$, with slot limits $Q_i$ in descending order and zeros appended if necessary. None of their gains can exceed any ordinary gain placed with a marker. These two conditions certify the counting lower bound with equality.

Each `[v, m]` in `K_squared` contributes $v^m$ to $K^2$. Multiply these terms, or keep the compressed product as the exact answer. An empty list represents one. The fields `lower` and `upper` under `log2_K` are integers. Divide them by $2^{40}$ to enclose $\log_2 K$, with width at most $4\cdot 2^{-40}$. This cost measures a ratio of norms. The program makes no claim about a minimum number of quantum measurements.

### Why the arithmetic terminates

The solver compares squared gains as fractions. It can test the threshold $v^{n-r}\le(n/r)^{2r}$ by exact powers on small data. For large counts it uses refining integer bounds on binary logarithms. The checker always uses a separate logarithm algorithm.

Equality at the threshold is impossible for rational $v$. Write $n/r=A/C$ in lowest terms. Cancelling common exponents gives $v^L=(A/C)^J$ with $L=(A-C)/\gcd(A-C,2)$ and $\gcd(L,J)=1$. Equality would force $A$ to be an $L$th power. Since $A\ge6C$, we have $L\ge3$ and $A\le12L/5<2^L$. The refinements therefore eventually separate the two sides.

The solver normalizes a rational to $[1,2)$ and repeatedly squares it, extracting factors of two. At $b$ fractional output bits the mantissa is rounded down on a grid of step $2^{-b-4}$. The logarithmic loss per rounding is at most twice the grid step. These errors enter the original logarithm with weights $1,1/2,1/4,\ldots$. The final mantissa contributes less than $2^{-b}$, so two output units enclose the result. The checker instead sums $2\operatorname{atanh}((x-1)/(x+1))$ for the normalized mantissa $x$ by the positive series for the natural logarithm. It bounds the omitted tail and the truncation at each step before dividing by its independent bounds on $\log 2$.

### Reproducible checks

| Input in `cases/ordinary/` | What it tests | Optimal cost |
|---|---|---|
| `distinct.json` | 12 different real parts and heights, four caps of three | $K=\prod_{j=1}^6 (1+j/25)$ |
| `prescribed.json` | Reflection, degrees $1,5,3,4$ and a unit gain | $K=(541/461)^{3/2}$ |
| `threshold-low.json` | 13 roots, two markers, common cap six | $K=9/7$ |
| `threshold-high.json` | The same roots with cap seven | $K=1$ |
| `compressed.json` | Five rows, $4\cdot10^{18}$ occurrences | $40.3954611448\le\log_2 K\le40.3954611449$ |

The matching certificates are in `cases/ordinary/answers/`. The test driver compares them with regenerated answers and verifies each. It also generates a case with 4,096 different real parts and heights. In the compressed example the large degree is represented by five rows throughout. An expanded coefficient polynomial of that size is never constructed.

The nine small exhaustive cases cover 769,930 labeled assignments. For each subset used as a slot, the tests expand its squared modulus exactly. The larger endpoint value is a lower bound. Rational Bernstein coefficients, with subdivision when needed, prove that the value is also an upper bound throughout the interval. The 5,130 subset checks give an independent comparison with exhaustive optima. Further tests cover 21 invalid inputs, 21 altered certificates, duplicate JSON keys, two rational gains $10^{-300}$ apart on opposite sides of the threshold, and 224 exact checks of the logarithm enclosures. Compare the test output with `cases/ordinary/checks.txt`.
