# Balanced packets with a guaranteed saving

`guarantee.allocate(data)` splits a polynomial given by its roots into
balanced packets. It uses exact rational comparisons, even for repeated
roots with very large multiplicities. No estimate of the input norm or
budget is needed.

## Use

Run Python 3.12 in the directory containing `packet_io.py` and
`guarantee.py`. Both use only the standard library.

```python
from guarantee import allocate

data = {"k": 3, "sites": [[-1, 7], [1, 6], [0, 2]]}
rows, meta = allocate(data)
print(rows)  # [[3, 2, 0], [2, 2, 1], [2, 2, 1]]
print(meta)  # {'path': 'signed', 'anchor': None, 'positive_end': -1}
```

Here the first packet is $(x+1)^3(x-1)^2$. The other two each contain
two copies of each endpoint root and one copy of the root at zero.

The input follows `packet_io.problem`. Supply an integer `k` with
$2\le k\le n$, where $n$ counts all occurrences, and one list.

| List | Entry | Meaning |
| --- | --- | --- |
| `roots` | `[a,b]` | One root $a+ib$ |
| `sites` | `[a,b,count]` or `[a,count]` | Copies of $a+ib$ or $a$ |
| `quadratics` | `[a,h,count]` or `[a,count]` | Copies with squared modulus $(x-a)^2+h$ or $(x-a)^2$ on the real line |

Use integers or rational strings such as `"-3/7"` for coordinates, with
$h\ge0$. Counts are positive integers. The optional `q` must equal
$Q=\lceil n/k\rceil$. Each output column corresponds to one input
entry, including repeated entries. Each row gives its multiplicities in
one packet. The first $n\bmod k$ rows have size $Q$ and the rest have
size $\lfloor n/k\rfloor$.

## What is guaranteed

Take all norms on $[-1,1]$. Let $P=\prod_z(x-z)$ and let $P_i$ denote
the product in packet $i$. The **amplitude cost** is
$K=\prod_i\|P_i\|_\infty/\|P\|_\infty$. The logarithmic loss $L$
is the log of the same ratio with each root in its own packet. It
measures how much one pays when different roots peak at different
endpoints. The all-degree theorem in the paper gives

$$
\log K\le L-\min\{7/20,\theta L\},
\qquad \theta=\frac{Q-1}{n-1}.
$$

This is an upper bound for the returned allocation. Under budgets
$Z=\sum_z (1+|z|)^{-2}\le u$ and $L\le\Lambda$, with $0<u\le n$,
$0\le\Lambda\le\log(1+u/k)$ and $\theta\Lambda\le7/20$, the
worst-case optimal log cost is exactly $(1-\theta)\Lambda$.
The algorithm need not minimize the cost on an individual input.

For an optional continuous estimate on moderate examples, the companion
`certify.py` exposes `assess(data, rows, bits=20)`. This returns an
enclosure and a count of visited cells. Allocation itself never calls
the norm evaluator.

## How the choice is made

Normalize each linear factor to have maximum modulus one. Its smaller
endpoint modulus is $\sqrt R$, with
$R=((1-|a|)^2+h)/((1+|a|)^2+h)$. Call $1-\sqrt R$ its deficit.
A root with $a<0$ has its deficit at $-1$ and a root with $a>0$ at
$+1$. Let $d$ be the largest deficit. The field `meta["path"]`
identifies the returned assignment.

* `singletons` handles $n=k$. The `common` case has an endpoint
  maximizing every factor. A cyclic deal suffices in both cases.
* `short` applies when $k<n<2k$ and both sides occur. A root with
  largest deficit takes a largest packet with the strongest opposing
  root. The rest are dealt cyclically.
* Otherwise the algorithm first gives opposite signs to the two sides.
  It rounds each deficit down to
  $(1-R)/(1+\lceil4096\sqrt R\rceil/4096)$, then reduces the side
  with larger total so that the two masses match. It deals consecutive
  blocks of $k$ descending weights against ascending running totals.
  Only the last partial block gets dummy zeros, sorted into that block.
  Every dummy goes to a different packet and vanishes from the output.
* Sum the smaller of the two masses in each packet to obtain $S$.
  For $S\ge5d/6$ the method returns the `signed` assignment. Otherwise
  `large` takes a largest deficit together with the $Q-1$ strongest
  opposing entries, filling any shortage with zero opposing deficits.
  If $1-6S/5>0$, the comparison is exactly $(1-6S/5)^2\le\min R$.

The `positive_end` field identifies the side signed positively during
the trial, even if the trial was discarded. The `anchor` field gives
the zero-based site of the chosen largest deficit. Unused fields are
`None`. Ties use input order for sites and packet order for current sums.
Longer packets are moved to the front only at the end of the signed deal.

With $s$ input entries, a run furnishing complete identical rows adds
the same offset to all packet totals. The program batches these rows and
processes individually only rows crossing a site boundary or containing
padding. It uses $O(s\log s+ks\log k)$ rational operations and
comparisons, at most $s$ integer square roots and a dense $k\times s$
output. Bit costs depend on the input precision and count lengths.

## Reproduce the checks

```sh
python3 -BSO guarantee_test.py > observed.txt
diff -u expected.txt observed.txt
```

The test oracle expands small inventories and compares each entry of
the result with a literal deal. Large-count checks use compressed input
throughout. Endpoint-zero examples use the exact maximum of
$t^a(1-t)^b$. In the one-marker family, the root $-1/3$ is accompanied
by $N=n-1$ copies of $1/(8N)$. The endpoint ratio of the copies together
is $(1+2/(8N-1))^N\le\exp(2/7)<2$, so the marked packet peaks at
$+1$. Optimality requires it to contain exactly $Q-1$ copies.

The last comparison regenerates the
[60 earlier inputs](https://github.com/nazeeh111/open-physics/blob/b53ab2c03c421d3f387a01065983f393c4e80ebb/problems/parallel-qsp/tradeoffs/factor/polish_tests.py)
with seed 19043 and visits 8,400 partitions up to packet permutations.
All real parts satisfy $|a|\le1/3$, so the harmonic-mean bound in the
paper puts every subproduct maximum at an endpoint. Squared costs can
therefore be compared as exact rationals. The allocation reaches the
optimum on 18, 15 and 19 of the 20 inputs at widths 2, 3 and 4
respectively. The largest observed ratio of amplitude cost to optimum
is at most 1.247113, rounded up. These counts describe this test set.
