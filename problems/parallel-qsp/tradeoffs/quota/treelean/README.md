# Exact decision-tree bounds for count quotas

A quota question chooses a group $G$ and a nonnegative integer $d$, then asks whether the input row $S$ has $|S\cap G|\le d$. Both choices may depend on every earlier answer. The Lean proofs count binary tree leaves and measure depth by the largest number of questions on a path. The labels can be queried individually, including labels of equal weight.

## Two exact results

**Alternating levels.** Let $F_0\subset\cdots\subset F_L$ be nested, with $|F_i|=|F_0|+i$. A pool $B$ is disjoint from the fixed sets. Choose any $L\le k\le |B|$. At level $i$ the legal rows are

$$
     F_i\cup C,\qquad C\subseteq B,\qquad |C|=k-i.
$$

The required bit has a fixed value at each level and changes at every step. No answer is prescribed off this family. Every solving tree has at least $L+1$ leaves. For **every** depth budget $d$ with $L+1\le2^d$ there is a solving tree of depth at most $d$ with exactly $L+1$ leaves. Its questions use only the count in $B$.

**Three weights.** Among $2m$ labels, give $r+1$ labels weight $+1$, another $r$ weight $-1$ and all remaining labels weight zero. On every row of size $m$, return true if and only if the weight sum is at least one. Put

$$
       \ell=2r+1,\qquad L=\min(\ell,2m-\ell).
$$

For leaf budget $c$ and depth budget $d$, a tree exists **if and only if**

$$
                    L+1\le c\quad\text{and}\quad L+1\le 2^d.
$$

In particular one tree attains the least leaf count $L+1$ and least depth $\lceil\log_2(L+1)\rceil$. In Lean the depth condition is given by the equivalent integer power inequality.

## The lower bound

Induct on the structure of the tree. At a leaf, levels zero and one would demand different answers if $L>0$. At an internal node suppose that the two children together have at most $L$ leaves. Write $s$ for the smaller child's leaf count. Among rows of equal size, complementing the queried group reverses the count order. Thus routing to the smaller child is downward closed in the count of a suitable group.

Choose $s$ labels $D$ from the pool inside this group if possible. Otherwise choose them outside, which is possible because $2s\le L\le |B|$. In the first case, keep $D$ selected and use levels $0$ through $L-s$. In the second case, keep $D$ omitted and use levels $s$ through $L$. Both restrictions give another valid problem of length $L-s$.

Suppose one restricted row reaches the smaller child. Fix the labels of that row outside $D$ that came from the free pool. In the first case move forward through the next $s$ levels, omitting arbitrary members of $D$ as new fixed labels enter. In the second case move backward through $s$ levels, inserting arbitrary members of $D$ as fixed labels leave. Neither operation increases the queried count. Thus the smaller child solves a complete problem of length $s$ with only $s$ leaves, contrary to induction. All restricted rows must reach the larger child. It too has too few leaves, since its restricted problem has length $L-s$.

The formal proof allows arbitrary $F_0$, extra labels in the pool and fully adaptive groups and quotas. It uses neither a fixed order of questions nor a comparison of only two selected rows.

## The two weight regimes

Order the nonzero labels alternately, beginning with a positive label. At level $i$ fix the first $\max(0,\ell-m)+i$ labels in that order and fill to size $m$ with any available zero labels. The weight is always zero or one and alternates. This gives the required chain of length $L$. In particular, if $m<\ell$ the initial weight need not be zero.

For the matching upper bound, let $p,q,z$ be the counts of positive, negative and zero labels. The program first identifies half the queried count rounded down by a binary search. Each comparison with an integer $j$ uses the original count threshold $2j+1$. Each resulting value needs only one more question.

| Regime | First identify $u$ | Final true condition |
|---|---|---|
| $\ell\le m$ | $\lfloor(p+q)/2\rfloor$ | $p>u$ |
| $m<\ell$, $m$ odd | $\lfloor z/2\rfloor$ | $p>\lfloor m/2\rfloor-u$ |
| $m<\ell$, $m$ even | $\lfloor z/2\rfloor$ | $q\le m/2-1-u$ |

These conditions use $p+q+z=m$ and are equivalent to $p>q$. The odd integer $L$ gives $(L+1)/2$ first-stage values. In the first regime this implementation uses the nonzero count. Searching directly on the negative count also works there.

## Main declarations

All names below are under `QuotaTree`.

| Source | Formal result |
|---|---|
| `QuotaTree.lean` | Tree evaluation and depth, promised rows, valid restrictions |
| `TreeBound.lean` | `Tree.chain_bound` for the adaptive lower bound |
| `TreeSearch.lean` | `Tree.search` and `Tree.match_chain` for the matching upper bound |
| `TreeSigns.lean` | `Signs.lower` for all multiplicities, `Signs.lower_room` for $m\ge\ell$ |
| `TreeOptimal.lean` | `Signs.budgets` for simultaneous feasibility |
| `TreeChecks.lean` | An explicit four-leaf tree on six labels and exact checks for eight and ten labels |
| `TreeAxioms.lean` | Dependency reports for the preceding sources |

This supplement proves the finite tree statements. Applying them to a polynomial certificate requires the separate analytic argument showing when a strict leaf determines the weight bit and when the bit certifies the desired bound. The result does not cover arbitrary arithmetic queries, general computation or quantum measurements.

## Replay

Use Lean and mathlib 4.19.0 with Python 3.9 or newer. From this directory, with elan managing Lean, run

~~~sh
lake update
lake exe cache get
lake env python3 -B audit.py
~~~

If the pinned toolchain and compiled mathlib are already on `PATH` and `LEAN_PATH`, use `python3 -B audit.py` directly. The script uses only the Python standard library. It rebuilds the seven local modules in a fresh temporary directory, promotes warnings to errors, matches 79 explicit declarations to their dependency reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The negative control asks Lean to assign three leaves to the explicit four-leaf tree and requires rejection.
