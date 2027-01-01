# When can a single quota prove an optimum?

A [two-group certificate](../../../lift/README.md) divides the allocations into two classes by one count. Each class gets a pair of test points. The solver can subdivide the classes further. The question here concerns **no further subdivisions**. Can *any* choice of the group, count threshold and two probe pairs improve the lower bound $K\ge1$?

For roots with real parts in $[-1/\sqrt2,1/\sqrt2]$ the question has a complete answer. One sort and two binary searches identify the two class minima to check. If an improvement is possible, the method finds the exact optimum. If the test fails, this family of proofs cannot even certify a strict gain above one. The true optimum can still exceed one.

## The certificate class

Use $n$ root occurrences, writing $Q_i(t)=(t-a_i)^2+h_i$ with $h_i\ge0$. Occurrences with identical coordinates may instead be kept as a single site with an integer count. Let $S$ range over subsets of size $m$, with $1\le m<n$. The two prescribed degrees are $m$ and $n-m$. For the balanced solver, $m=\lfloor n/2\rfloor$.

Define $P_S(t)=\prod_{i\in S}Q_i(t)$ and $P=P_{[n]}$. Write $H=\max_{[-1,1]}P$. The cost of $S$ has square

$$
K(S)^2=C(S)/H,\qquad C(S)=(\max P_S)(\max P_{S^c}).
$$

A group $G$ and quota $d$ give the two classes

$$
\mathcal A=\{S:|S\cap G|\le d\},\qquad
\mathcal B=\{S:|S\cap G|\ge d+1\}.
$$

For probes $x,y$ write $U(S)=P_S(x)P_{S^c}(y)$ and $V(S)=P_S(y)P_{S^c}(x)$. A certificate takes the minimum of $U$ on the first class and the corresponding minimum, possibly at different probes, on the second. The smaller minimum bounds every $C(S)$ from below. The existing reader also uses $C(S)\ge H$. Call the certificate **strict** when both probe minima exceed $H$. An empty class gives no restriction. We study this mathematical certificate independently of norm enclosure tolerances.

## Theorem

Suppose $|a_i|\le1/\sqrt2$ for every occurrence. Put

$$
r_i=\frac{Q_i(-1)}{Q_i(1)},\qquad R=\prod_i r_i,\qquad r(S)=\prod_{i\in S}r_i .
$$

Sort the $r_i$ into increasing order, retaining multiplicities. Use the crossing procedure below to propose one prefix $G=\{1,\ldots,f\}$ and one quota $d$. If there is no proposal, no strict certificate exists. Otherwise compute

$$
A = \min_{S\in\mathcal A} r(S),
\qquad B = \min_{S\in\mathcal B} R/r(S).
$$

A strict certificate exists **if and only if**

$$
\min(A,B)>\max(1,R).
$$

When this holds, the proposed partition of the allocations is unique up to exchanging its two classes. The exact minimum of $K^2$ is $\min(A,B)/\max(1,R)$. One attaining subset is obtained during the computation. This statement covers arbitrary first degree $m$. The [standard proof format](../../../software/lift_check.py) fixes $m=\lfloor n/2\rfloor$ and allows its short endpoint record `E` for $|a_i|\le1/2$.

### Why only the endpoints matter

The [vertical strip lemma](../../strip/scalar.tex) gives for each $t\in[-1,1]$ one weight $p(t)\in[0,1]$ valid simultaneously for all the roots, with

$$
Q_i(t)\le Q_i(-1)^{p(t)} Q_i(1)^{1-p(t)}.
$$

Take $X=P(-1)$, $Y=P(1)$ and now use $U,V$ for the probes $-1,1$. Then $H=\max(X,Y)$, $U=Yr(S)$, $V=Y R/r(S)$ and

$$
C(S)=\max\{X,Y,U(S),V(S)\}.
$$

For any proposed probes $s,t$ with $p(s)\ge p(t)$, the same weight for every occurrence yields

$$
P_S(s)P_{S^c}(t)
\le X^{p(t)}Y^{1-p(s)}U(S)^{p(s)-p(t)}.
$$

If the left side exceeds $H$, the right side is at most $U(S)$ since it is a weighted geometric mean of $X,Y,U(S)$ and $X,Y\le H$. If $p(s)<p(t)$ the analogous conclusion holds with $V(S)$. Hence each class of a strict certificate admits replacement by a single endpoint orientation without reducing its bound.

Both classes are nonempty and must use opposite orientations. Otherwise all $m$-subsets satisfy $U>H$, or all satisfy $V>H$. The geometric mean of $U$ over these subsets is $X^{m/n}Y^{1-m/n}\le H$, and similarly for $V$. Exchanging the classes if needed gives $U>H$ on $\mathcal A$ and $V>H$ on $\mathcal B$. The exchange amounts to replacing $G,d$ by $G^c,m-d-1$.

Since $UV=XY\le H^2$, these inequalities force $U>V$ on the first class and $U<V$ on the second. They also imply $C=U$ and $C=V$ on the respective classes. This proves the formula for the optimum once the correct cut is found.

### Why the cut is unique

For any $i\in G$, $j\notin G$, choose $d$ other members of $G$ and $m-d-1$ other members of $G^c$. This is possible because both classes occur. Adding $i$ gives a low row in $\mathcal B$, and adding $j$ gives a high row in $\mathcal A$. Replacing $i$ by $j$ must therefore strictly increase $r(S)$, forcing $r_i<r_j$. Thus $G$ is a strict prefix of the sorted list. A tie cannot be split. The same argument applies to repeated occurrences with count constraints only from the inventory.

To find the boundary, start with the first $m$ sorted occurrences, and move to the last $m$ as follows. On move $j$ take position $m-j+1$ and advance it one position at a time to $n-j+1$, leaving the $j-1$ largest and the $m-j$ smallest positions fixed. The subsets at the ends of the moves consist of the $m-j$ smallest and $j$ largest positions.

Call a subset high if $r(S)^2>R$. This predicate is monotone on the path. A strict certificate requires a low first subset and a high last subset. Find the first move ending high by binary search on $j$, then the first high position $t$ on that move by a second binary search. Under a strict certificate, crossing from low to high requires the moving position to leave the group. Necessarily

$$
f=t-1,\qquad d=m-j.
$$

The first equality identifies the prefix. The second counts the $m-j$ smallest positions still in that prefix after the crossing. These values are forced for every strict certificate. A tie at the threshold elsewhere, a failure of either minimum or a missing transition precludes a strict certificate.

The implementation in [crossing.py](crossing.py) compares products by integer arithmetic after cancellation of known powers. It stores counts at the $s$ distinct sites. Each test of a subset uses at most $s$ rational powers and products. There are $O(\log n)$ such tests after sorting. Bit lengths of the products can be proportional to the total degree, even for short input.

### Two greedy minima

For $A$ take the $d$ smallest entries of the prefix and the $m-d$ smallest outside it. A minimizer may always take the full quota since prefix entries are strictly smaller. For $B$ maximize $r(S)$ by taking the largest $d+1$ prefix entries and the largest $m-d-1$ outside it. These choices are feasible at the crossing. The smaller of the resulting two prices gives the row. This completes the proof.

## A shorter rule at equal degrees

Let $n=2m$. Here one can work with arbitrary positive probe values, even outside the strip. For probes $x,y$ sort by $r_i=Q_i(x)/Q_i(y)$ and put

$$
g_j=r_{2j}/r_{2j-1}\qquad(1\le j\le m).
$$

If a strict certificate uses $x,y$ on its first class, its prefix necessarily has length $2j-1$, quota $j-1$, and

$$
g_j > \prod_{\ell\ne j}g_\ell .
$$

Thus the unique largest gap among the odd indices gives the only candidate. [oddgap.py](oddgap.py) finds it without expanding counts. This inequality is a necessary test. The greedy minima must still be checked against the continuous full norm.

**Proof.** A row and its complement cannot belong to the same class, since their two probe products multiply to $P(x)P(y)\le H^2$ for the pair used on that class. This also implies the second class can use $y,x$ by complementation. The counts in $G$ over all $m$-subsets range over a consecutive interval symmetric about $|G|/2$. Avoiding two complements on either side forces $|G|=2d+1$. The preceding exchange argument gives a strict prefix for the first pair. Write $j=d+1$.

The subset of odd positions takes $j$ entries of the prefix. Replace $2j-1$ by $2j$ to get a subset $S$ in $\mathcal A$. Consequently

$$
H^2 < U(S)^2=P(x)P(y)\,\frac{g_j}{\prod_{\ell\ne j}g_\ell}
\le H^2\,\frac{g_j}{\prod_{\ell\ne j}g_\ell}.
$$

This proves the rule. In particular, if a given nonunit optimum has unique maxima on its two factors, any exact certificate of this form must use those maxima on the class containing that optimum. The fixed-probe rule then gives the only candidate up to orientation. Approximate peak locations need not give equality.

## A successful family and a limitation

For $m\ge3$ and $\epsilon\in\{0,1\}$ put $b=1+1/(8m)$. Take real sites $a=(v-1)/(v+1)$ with the following values.

| $v$ | $b^{-2}$ | $b^{-1}$ | $b$ | $2$ |
|---|---:|---:|---:|---:|
| Count | $m-1+\epsilon$ | $m-1$ | $1$ | $1$ |

Here $n=2m+\epsilon$, and the ratio of the two endpoint magnitudes of a single amplitude term is $v$. Every feasible row containing the last site has product of these ratios at least $2 b^{-2m}>1$. The other row has product at most $b^{2-m}<1$. The full product exceeds one since it is at least $2 b^{-3m}>1$. The normalized cost is therefore the reciprocal of the smaller row product. Taking all $m-1$ copies of $b^{-1}$ with the single $b$ attains $K=b^{m-2}$. Membership of the strongest site separates the classes. The initial sign cut in the earlier solver cannot do so, as replacing the strongest site with the weak positive one preserves the number of negative sites while reversing the orientation. Further branching is available to that solver.

For a contrasting family let $b=9/8$ and take $v=b^w$ for $w=-5,-3,-1,1,3,5$ with the same positive odd multiplicity $c$ at each site. The first degree is $3c$. Each row weight sum is odd. The full sum is zero, so $K$ is $b$ raised to the absolute row sum. Select $(c-1)/2$ copies of every site and one more of each of $-5,1,3$. This proves the optimum is exactly $b$. Yet there are three equal positive log gaps at odd boundaries $c,3c,5c$. None can dominate the other two. The strip theorem and the equal-degree rule show that **no single quota at any probes can certify even $K>1$** for this family. Extra cuts or a parity argument can provide stronger evidence.
