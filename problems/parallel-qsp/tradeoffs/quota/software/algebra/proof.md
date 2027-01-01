# How the finite search covers the square

The algorithm returns rigorous rational enclosures for the **best balanced one-quota bound**. The argument below explains the exact candidate set, including why one can recover maximizing pairs. It supplements the article's sections on the sorted formula and the finite search.

## The quantity being bounded

Take $n=2m$ or $2m+1$. Let $P_S$ be the product of the squared distances $Q_i(t)=(t-a_i)^2+h_i$ on a set of labels $S$, counting repetitions. Let $P$ be the full product, $H=\max_{[-1,1]}P$ and $U_S(x,y)=P_S(x)P_{S^c}(y)$. At a pair with positive values sort in increasing order of $Q_i(x)/Q_i(y)$, using label positions beginning at one. Define

$$
R_j=\{1,\ldots,j-1\}\cup\{2j,\ldots,m+j\}, \qquad
F(x,y)=\max_{1\le j\le m} U_{R_j}(x,y).
$$

The sorted formula gives $\Lambda^2=\max F/H$. In brief, geometric averaging excludes a strict quota unless the expected occupancy $m|G|/n$ is strictly between the quota and the next integer. After exchanging the two classes as needed, the group has size $2j-1$ and quota $j-1$. For fixed probes, moving the smallest ratios inside that group maximizes the first-class minimum. Its greedy minimizing row is $R_j$. If that price is above $H$, reversing the probes suffices for the other class. In even degree this follows by complementation. In odd degree multiply the first-class inequalities on all $m+1$ ways to discard one label from the complement of a second-class row $S$. A first price $p>H$ gives $p^{m+1}\le U_S(y,x)^mP(y)$.

For every strict group, $U_S(x,y)>H$ identifies its first class exactly, since the reversed price on the second class exceeds $H$ and the two prices multiply to $P(x)P(y)\le H^2$. Exchanging one member and one nonmember across the quota boundary then shows that **every inside ratio is strictly smaller than every outside ratio**. The same argument uses cross products at zero distances.

The max-min characterization of $F$ also applies to two arbitrary nonnegative arrays in place of the values of the $Q_i$. It shows that $F$ is continuous and nondecreasing separately in every array entry. If one site has both values zero, the result is zero. Otherwise order a pair of values $a,b$ by $a/(a+b)$, including when $b=0$. This gives the same order as the ratio for positive values. Replacing $a,b$ by $a+\epsilon(a+b), b+\epsilon(a+b)$ preserves that ordering, so the positive formulas extend by continuity.

For many copies of one site, [geometry.py](geometry.py) computes the price without scanning the copies. With sorted positive ratios $r_i$ the successive prices have quotient

$$
   \frac{U_{R_{j+1}}}{U_{R_j}}=\frac{r_j r_{m+j+1}}{r_{2j}r_{2j+1}} .
$$

The quotient changes only where one of those four positions crosses a cumulative site count. Between changes, testing both ends of the geometric progression suffices. The same perturbation proves this rule for zero entries.

## Where the ordering can change

Write $Q_i(t)=t^2+p_i t+c_i$. Removing the common diagonal factor from the pairwise comparison gives

$$
   \frac{Q_i(x)Q_j(y)-Q_j(x)Q_i(y)}{x-y}
       = Axy+B(x+y)+C,
$$

with $A=p_j-p_i$, $B=c_j-c_i$, $C=p_i c_j-p_j c_i$. For distinct sites,

$$
 B^2-AC=\big((a_i-a_j)^2+h_i+h_j\big)^2-4h_i h_j>0 .
$$

Thus every switch is the decreasing graph $g(x)=-(Bx+C)/(Ax+B)$ wherever defined. It may be a line. Coincident graphs are collapsed by primitive integer normalization. Vertical and horizontal lines through real zeros need no special cuts. Off the diagonal the bounded ratio $Q_i(x)/(Q_i(x)+Q_i(y))$ is continuous, even at those zeros. On the diagonal every price equals $P(x)$ and this baseline is tested separately.

To sample the open faces, add the two horizontal edges. On each graph or edge cut its parameter interval at all intersections with other graphs, the diagonal, its pole and the ends of the interval. The necessary cut coordinates have degree at most two. At a rational abscissa between consecutive cuts where the graph is inside the square, look just above and below the graph. Use the midpoint to the next boundary on that vertical line, including the diagonal and square sides. An edge has only one incident side.

Each incident order is fixed along an open arc, since different comparisons cannot change sign there and the coincident comparisons reverse in a fixed way across the arc. Every open face has such an incident side. Intersect it with a vertical line avoiding all vertex and pole abscissas. An open interval of the slice cannot have both its ends on the diagonal. At least one end lies on an open graph or horizontal edge. This samples all required orders with $O(s^4)$ sample points for $s$ distinct sites. It is an alternative to sampling every vertical slab. The cost of finding each sample and processing its order is additional.

[The quadratic arithmetic](exact.py) represents a cut by a triple $(a,d,c)$ denoting $(a+\operatorname{sign}(d)\sqrt{|d|})/c$. Rational cuts have $d=0$ and are reduced. Every irrational cut comes from an irreducible primitive quadratic with positive leading coefficient, so equal real roots have identical keys. Integer square-root intervals are refined until the distinct keys separate. This handles concurrent intersections and exact equality without a numerical tie tolerance.

## Which critical points suffice

Strictness forces the odd prefix $2j-1$ to end at a site boundary. This condition persists on both sides of any open arc through a strict maximizer, by strict separation and continuity. The algorithm records just these possible indices at each sampled order.

* **Inside an open face**, a selected product $A_1(x)A_2(y)$ is at most $F$ and attains the maximum there. Both factors are positive at that point, so each coordinate is stationary in its interval. On a square edge the free coordinate is stationary or at an endpoint. The search takes all pairs of these univariate candidates, including both endpoints for each factor.
* **On an open switch**, the selected products from the two sides agree along the switch by continuity of the sorted price for that index. Their common restriction must be stationary. If the row does not change, the same smooth product is bounded by $F$ on an entire neighborhood and the first test suffices. The option `--all-arcs` also solves such restrictions.
* **At a vertex**, test the coordinates of the intersection. This includes switch crossings and all four sides, with the diagonal already accounted for.

For an ordinary factor each term in its logarithmic derivative is a count times $Q_i'/Q_i$. On a switch $y=N(x)/D(x)$ substitute

$$
 Q_i(y)=\frac{(N(x)-a_iD(x))^2+h_iD(x)^2}{D(x)^2}.
$$

For the resulting product of powers of polynomials $q_i$ with integer exponents $w_i$, clear denominators in $\sum_i w_i q_i'/q_i$. The numerator has degree $O(s)$. Remove repeated factors and common roots with the factors that were divided out, including the poles. A positive maximum cannot be lost there. Univariate endpoint candidates are treated explicitly and diagonal candidates by the baseline. Equations with the same reduced polynomial on the same graph can share a representative row.

A nonzero switch product cannot be constant here. For a line there is positive polynomial degree. Otherwise the denominator has a real zero $t_0=-B/A$. None of the pulled-back numerators vanishes there. For a constant, the first-coordinate factors must supply a zero of order $2(n-m)$ at $t_0$. Since $m\le n-m$, this would force $n=2m$ and every selected root equal to the real point $t_0$. Each remaining pulled-back numerator must then be constant. Its quadratic coefficient forces that root to equal $g(\infty)=t_0$ as well. A single site cannot generate a switch. Thus every strict maximizer is covered by the finite list, even when there are ties.

## From algebraic points to a rational enclosure

[The polynomial code](exact.py) uses integer Sturm chains, with remainders rescaled only by positive factors. A square-free polynomial has one simple root in each retained half-open interval $(l,h]$, or a known rational singleton. A sign-change bisection is used only after the count is one and the excluded left endpoint is a nonroot. A shared root on the diagonal is recognized using the polynomial gcd and a Sturm count on the intersection of the isolators. Switch images use monotonicity, with the whole ordinate interval temporarily allowed if a coarse isolator still straddles a pole.

For every candidate box the [checker](quota_exact.py) evaluates the **original** $F$ at the midpoint and again on arrays of site-wise maxima over each coordinate interval. Convexity of a squared distance gives each maximum at an endpoint. Monotonicity of the max-min functional gives the upper bound even if the ordering changes inside the box. The midpoint supplies a feasible lower test. Thus extra stationary points outside their generating face cannot inflate the limiting answer. An analogous univariate calculation bounds $H$.

A box is discarded if its upper price cannot beat the attained diagonal value or is strictly below the best feasible sampled price. Every strict maximizer survives. A sole surviving entry determines a unique ordered pair because each isolated coordinate or parametrized vertex identifies at most one candidate. Different entries may be duplicates. Only a strict report includes this location information.

The strip shortcut uses the common endpoint weight for $|a_i|\le1/\sqrt2$. For rational inputs the inequality is strict in the coordinate bound. The strengthened strip lemma then gives a strict gain in replacing an interior probe whenever its price exceeds $H$. Hence a strict maximum must occur at one of the two opposite corners. The option `--all-arcs` disables this shortcut.

Finally divide lower prices by the full upper bound and upper prices by the full lower test, always including one. Precision doubles until the requested absolute widths hold after outward rounding. Each candidate box shrinks or is excluded, and there are finitely many. Continuity and $H>0$ guarantee convergence to the exact value. The method produces arbitrarily tight enclosures without relying on an equality test for products at distinct algebraic points. At a prescribed finite precision, a returned interval can still touch one without establishing equality.
