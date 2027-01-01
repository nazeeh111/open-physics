# Why the rectangular bounds are valid

Let $n=2m$ or $2m+1$. Treat the roots as labeled occurrences even when some are identical. For $Q_i(t)=(t-a_i)^2+h_i$ with $h_i\ge0$, write $P_S=\prod_{i\in S}Q_i$, $P=P_{[n]}$ and $H=\max_{[-1,1]}P$. A row $S$ has size $m$. Its probe price and true squared amplitude cost are

$$
U_S(x,y)=P_S(x)P_{S^c}(y),\qquad
K(S)^2=\frac{\max P_S\,\max P_{S^c}}{H}.
$$

A quota on a group $G$ separates the rows with $|S\cap G|\le d$ from the rest. Give each side its own pair of probes. The lower bound is the smaller of the two minimum probe prices divided by $H$, with an empty side ignored. Its best possible value over all groups, quotas and probe pairs is $\Lambda^2$. The diagonal gives $1\le\Lambda\le\min_S K(S)$.

## Reducing two classes to one oriented maximum

Here is a direct containment argument for the formula used by [the arithmetic module](rect_math.py). The second class can also be written as an upper quota, on $G^c$ with cap $m-d-1$. The two caps sum to $m-1$. At least one side has cap at least the floor of half its group size because $\lfloor |G|/2\rfloor+\lfloor |G^c|/2\rfloor\le m$. If that group has size $2j-1$, this side contains all the rows with at most $j-1$ group members. If it has size $2j$, delete one label from the group. Taking at most $j-1$ of the remaining labels implies taking at most $j$ of the original group. An unrestricted class contains any such family. It therefore suffices for an upper bound to consider the first-class minima for groups of size $2j-1$ and cap $j-1$, for $1\le j\le m$.

Conversely, suppose a canonical first-class minimum $p$ at $x,y$ exceeds $H$. Use $y,x$ on the other class. If $n=2m$, the complement of a second-class row is in the first class, so the reversed price is at least $p$. If $n=2m+1$, discarding any one label from the complement gives an admissible first-class row. Multiplying its $m+1$ prices gives

$$
p^{m+1}\le U_S(y,x)^m P(y)\le U_S(y,x)^m H .
$$

Thus the reversed price is even larger than $p$ in this case. The diagonal supplies the baseline if no class is strict.

At fixed probes with positive distances, sort the ratios $r_i=Q_i(x)/Q_i(y)$ in increasing order. Replacing a group member by an outsider with smaller ratio cannot reduce the class minimum. Every newly admissible row contains the former member and omits the outsider. Exchanging these gives a formerly admissible row of no greater price. Therefore the best group of size $2j-1$ can be the first $2j-1$ labels. A minimizing row uses the cheapest $j-1$ inside and the cheapest $m-j+1$ outside. Write

$$
R_j=\{1,\ldots,j-1\}\cup\{2j,\ldots,m+j\},
\qquad F(x,y)=\max_j U_{R_j}(x,y).
$$

It follows that $\Lambda^2=\max F/H$. As the maximum of finitely many minima of continuous functions, $F$ extends continuously through zeros. For a strict group the reversed-pair inequality and $U_S(x,y)U_S(y,x)=P(x)P(y)$ force every first-class price to exceed $H$ and every second-class price at $x,y$ to be below $H$. A swap across the boundary then strictly increases the ratio in going from the second class to the first. In particular the strict prefix never separates equal occurrences.

For repeated sites the code stores counts. The quotient of consecutive prices is

$$
\frac{r_j r_{m+j+1}}{r_{2j}r_{2j+1}} .
$$

Each index changes site only linearly often in the number of sites. Between changes the prices form a geometric progression. Only its ends need be checked. For the additive analogue the differences are constant on the same runs.

## Covering the entire probe square

All bounds are rational. Multiplying a site by a fixed positive integer multiplies all prices and the full norm by the same factor with its multiplicity. The code uses this fact to clear the input denominators. Probe denominators are retained. An interval is subdivided into two equal parts, and a square into four.

### 1. Site maxima

On $I_x\times I_y$ set $A_i=\max_{I_x}Q_i$ and $B_i=\max_{I_y}Q_i$. Each is the larger of two endpoint values, by convexity. Replacing the two probe values simultaneously by $A_i,B_i$ increases or preserves every price. A maximum of class minima is monotone in those values. The sorted-prefix calculation still applies because its exchange proof needs only positive numbers. This gives an upper bound even if no single pair of probes realizes all those values.

### 2. Centered slopes

Suppose no quadratic vanishes on the hull of the two intervals. Define

$$
\ell_i(t)=\frac{Q_i'(t)}{Q_i(t)}-\frac{P'(t)}{nP(t)}.
$$

For $x\ge y$ the identity

$$
\log U_S(x,y)-\frac mn\log P(x)-\left(1-\frac mn\right)\log P(y)
=\int_y^x\sum_{i\in S}\ell_i(t)\,dt
$$

gives an exact test. Bound each centered slope from above on the hull and apply the same group rule with additive scores in increasing order. If its result is nonpositive then every group admits a row with $U_S\le H$ on that triangle. For $x\le y$ apply the test to $-\ell_i$. A square crossing the diagonal must pass both orientations for this bound.

For a site of multiplicity $c_i$ let $[L_i,T_i]$ enclose its raw logarithmic derivative. The code uses

$$
\ell_i \le T_i-
\frac{\sum_k c_k L_k+c_i(T_i-L_i)}n .
$$

Intervals for $2(t-a_i)/((t-a_i)^2+h_i)$ use the endpoints where monotone and direct interval division otherwise. A common positive scale can be omitted in a sign test. A real zero in the hull disables this shortcut.

### 3. A stable prefix

It suffices for the first $2j-1$ labels to remain a valid prefix. The relative order inside that group may change. Compare each inside site $i$ to each outside site $k$. With $Q_i(t)=t^2+p_i t+c_i$, the cross difference satisfies

$$
\frac{Q_i(x)Q_k(y)-Q_k(x)Q_i(y)}{x-y}
=(p_k-p_i)xy+(c_k-c_i)(x+y)+p_i c_k-p_k c_i .
$$

This polynomial is affine in each variable separately. Four corners control its sign on the whole square. At a diagonal corner $t$ use $Q_i'(t)Q_k(t)-Q_k'(t)Q_i(t)$. For a square on the diagonal the reader considers each triangle separately. It tests the corresponding sign on the entire square, which is sufficient on that triangle.

Once a prefix is stable, **any fixed feasible row for that group** gives an upper bound on its minimum throughout the region. The code takes the row from the representative sorted order and bounds its two factors separately. Weak comparisons at singular points follow by continuity. If rank compression skipped intermediate ranks, the implementation keeps the simultaneous site bound. A stable-row improvement for a retained rank need not hold at an omitted rank.

### 4. Bounding a row on one interval

If $A_i,B_i$ are now the two endpoint values of a site, convexity bounds it by the affine secant at each parameter $s\in[0,1]$. For positive references $T_i$ use

$$
\prod_i Q_i(t)^{k_i}
\le\prod_i T_i^{k_i}
\exp\left(\sum_i k_i\frac{(1-s)A_i+sB_i-T_i}{T_i}\right).
$$

With references at one endpoint, a nonpositive total correction at the other proves an exact endpoint maximum. With $T_i=(A_i+B_i)/2$, the worst correction is $v=|\sum_i k_i(B_i-A_i)/(B_i+A_i)|$. For $v<1$ the rational bound $\exp(v)\le1/(1-v)$ suffices. Otherwise one can always take the product of individual maxima. This same routine bounds $H$ on an interval cover. A child retains any stronger bound from its parent.

## What a saved file proves

[The search](rect_search.py) stores an input fingerprint, the requested precision, one lower witness for $H$, an optional lower witness for a quota, and two subdivision trees. A plus means split and a dot means terminal. Both trees are in preorder, visiting lower intervals before upper ones and the $y$ children inside each $x$ child. A plane witness gives $x,y$ and zero-based indices of the odd group. The [checker](rect_check.py) rejects probes at real zeros and verifies **both** class minima by a direct greedy fill with the appropriate cap. Near a zero the search may use a small rational displacement.

Given full bounds $L\le H\le T$, witness price $p$ and a verified square cover proving $F\le\max(H,B)$, the checker returns

$$
\max(1,p/T)\le\Lambda^2\le\max(1,B/L).
$$

A centered-slope success means a bound by $H$ and contributes zero to $B$. A lower sample for $H$ is sufficient for a proof of impossibility if every other terminal bound is at most that sample.

## Why refinement helps, and where it can stall

Let $M_i=\max Q_i$ and $D_i=\max|Q_i'|$ on the full domain. For side length $w$, telescoping the price products shows that the simultaneous maximum overestimates a fixed point's price by at most $w(\prod_i M_i)\sum_i D_i/M_i$. Taking minima and maxima preserves that error bound. This gives uniform convergence under uniform refinement, without a useful general complexity guarantee.

A sufficient condition for finite exclusion is that $F$ reaches $H$ only at diagonal peak pairs, and at each such point the maximum of the class minima of the centered slopes is strictly negative for each sign. The slopes are continuous there. All sufficiently small neighboring squares pass the slope test. The compact remainder has positive slack, so sufficiently fine site bounds and a good enough lower witness for $H$ settle it. At an interior peak the corresponding weak inequalities are necessary for exclusion by moving $x$ a short distance in either direction with $y$ fixed. Equality can prevent the finite test from settling the question.

## Independent checks

[The allocation reference](rect_reference.py) changes variables to $t=(x+1)/2$, constructs each polynomial in powers of $t$, and converts it to the Bernstein basis. The largest control coefficient is an upper bound. Endpoints supply lower bounds. Midpoint subdivision uses integer de Casteljau updates, retaining a common denominator. Enumeration then bounds the optimum over the legal rows, with one representative per exchange when degrees agree.

[The separate audit](rect_audit.py) checks both sides of the reported amplitude interval on the seven smallest inputs. It tests the odd-class containment for every labeled group and cap, independently prices every row at the displayed lower witness, and generates a fresh square cover for the upper bound. For an asserted upper value $u$, the audit tries to cover each odd class with at least one row having a Bernstein upper bound at most $u^2L$. Near the diagonal it also uses the polynomial

$$
(n-m)P'_S P_{S^c}-mP_S P'_{S^c}.
$$

This is $nP$ times the centered derivative sum. Its Bernstein coefficients certify the sign on a common ancestor interval whenever the full polynomial has positive lower controls there. Rows may differ by class and orientation. This verification uses all labeled rows and no sorted-prefix computation.
