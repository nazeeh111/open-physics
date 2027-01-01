# Why the worst cost is exponential in the number of slots

Here is a short proof of the order result. It assumes the fundamental theorem of algebra, partial fractions and the maximum modulus principle. The lower example comes from the supplied research note. The upper proof simplifies the [companion paper’s root exchange argument](https://github.com/nazeeh111/open-physics/blob/255b6a2be2c5270238b972653396d82a7b981eaf/problems/parallel-qsp/paper/direct.pdf) for this purpose. The [long paper](paper/tradeoffs.pdf) proves stronger bounds and gives algorithms. A [later proof](saving/saving.pdf) reduces the upper bound to $(Cq^{1-a})^{k-1}$ with absolute constants $C$ and $a>0$. This short argument is enough to establish the stated order. The [audit](PRIOR.md) also reconstructs the note’s moment argument.

Let $k\ge2$ be the number of slots, $q\ge1$ the degree cap on each amplitude, and $D=kq$. All norms below are maxima of absolute values on $[-1,1]$. For each real polynomial $R$ of degree $2D$ that is nonnegative on the real line and has norm one, choose the cheapest identity $R(x)=\prod_{j=1}^k |F_j(x)|^2$ valid at every real $x$, with $\deg F_j\le q$. The cost is the product of the amplitude norms. Take the supremum over $R$ to get $W(k,q)$. We will prove

$$
(2q)^{2k/9}\ \le\ W(k,q)\ \le\ (2q)^{4k}.
$$

### Where the gap closes

The elementary lower bound already has the correct exponent on several restricted families. At two locations we can also ask which integer multiplicities do the most damage. [The exact search](twosites/README.md) compares neighboring counts after reducing the range by the earlier two-site theorem. One needs a count calculation even when the total degree is fixed. For ten slots of degree four the strongest pair has multiplicities 4 and 36.

A different restriction allows any number of distant locations. For two slots and amplitude degree $n=2q$, suppose only $n^{o(1)}$ root occurrences are within distance $n^{-o(1)}$ of the interval. Then the worst power is [exactly $1/2$](duality/duality.pdf). Keeping every root at least $n^{-o(1)}$ away from both endpoints reduces it to $1/4$. These powers concern $K$, before squaring to form a multiplier.

### Why real roots admit a sharper answer

For $P=AB$ with real roots, a sign on each occurrence records which side takes it. Where both factors are nonzero the signed log distance sum is $S=\log|A|-\log|B|$. One can bound the two maxima at separate points by raising each point vertically until $|P|$ reaches $e\|P\|$ or the height reaches one. This raises every distance to a real root. Adding the two resulting log estimates gives

$$
 \log\frac{\|A\|\|B\|}{\|P\|}\le 1+\tfrac12(\max S-\min S)
$$

on these raised tests. The difficult step is to choose balanced signs so the range of $S$ is at most $(1+o(1))\log\deg P$. The [real-root proof](realroots/realroots.pdf) orients successive pairs, moves even signed counts across gaps and keeps a separate ordering at the two ends. This argument establishes the sharp exponent and gives no numerical threshold for the small exponent error.

### A stronger lower estimate with many factors

The two-site argument below establishes the power $h_k=\lfloor k^2/4\rfloor/k$ in a lower bound for every $q$. A [different construction](game/game.pdf) puts groups of roots at scale $1/q$ near both endpoints. For an absolute $C$ and $k\ge2$, $q\ge6$, it gives

$$
 W(k,q)\ge q^{h_k}(66.43)^{k/4}\exp(-C-Ck\log(q)/q).
$$

The improvement over the [earlier base 64](rates/README.md) concerns the factor exponential in $k$. For arbitrary complex roots the [two-slot exponent](../paper/circles.pdf) is now $1/2$. The same paper bounds the upper coefficient at growing $k,q$ by $1/2$. The sharp power for $k>2$ remains open. For all real roots the [many-factor construction](manyreal/README.md) gives an upper coefficient $1/3$ for $k\log q$ as $k,q$ grow. The lower estimate has coefficient $1/4$ in this limit.

### Where regularity removes degree growth

Take the midpoint quantiles of a density comparable to a fixed Jacobi weight. The [constructive estimate](quantiles/README.md) gives a cost at most $C^k$ for all balanced sizes. For independent samples, almost surely for every sufficiently large degree and every width, the cost per factor is at most $C(2+(\log q)/k)^C$. Both statements use the distribution hypotheses.

A different route studies the points at which the limiting log potential is largest. Under the endpoint condition and the other hypotheses in the [seven-peak result](peaks/README.md), the sharp fixed-width upper power is $\lfloor k^2/4\rfloor/k$. In the joint limit the sharp coefficient is $1/4$. These are class bounds and some laws permit much lower costs. [Interior intervals of maxima](plateau/README.md) give upper coefficient $1/4$ under additional hypotheses. Sharpness in that class remains a separate question.

## Turn the problem into a choice of partners

Global nonnegativity forces real roots to have even multiplicity. Take one copy for each two. From each pair of nonreal conjugate roots take the one in the upper half-plane, again counting multiplicity. Call the resulting list of $D$ roots the objects and let $P$ be the monic polynomial with these roots. Then $R=|P|^2/\|P\|^2$ on the real line.

An assignment puts $q$ objects in each slot. Let $P_j$ be the monic product of the corresponding linear factors. Its cost after normalizing the full response is

$$
K=\frac{\prod_{j=1}^k\|P_j\|}{\|P\|}.
$$

This accounts for every possible cost. Indeed, the real-line identity is a polynomial identity after replacing each squared magnitude by the polynomial times its coefficientwise conjugate. Each object must occur in one amplitude, possibly conjugated, which does not change its magnitude at real inputs. The leading coefficient fixes the product of the scales.

## A lower bound that defeats every grouping

Put $r=\lfloor k/2\rfloor$, $t=D/r$, $B=t^{1/(t-1)}$ and $a=(B-1)/(B+1)$. Consider

$$
P(x)=(1+x)^r(x-a)^{D-r}.
$$

Its maximum magnitude occurs at $1$. To see this, put $u=(1+x)/2$. The ratio $|P(x)/P(1)|$ is the $r$th power of

$$
u\,|(1+B)u-B|^{t-1}.
$$

Where the expression inside the absolute value is nonnegative, both factors are at most one. On the other part the maximum occurs at $u=B/(t(1+B))$ by differentiation. Its value is $B(1-1/t)^{t-1}/(1+B)<1$, using $B^{t-1}=t$.

At most $r$ slots can receive a root at $-1$. In each remaining slot, evaluating at $-1$ instead of $1$ increases the magnitude by $B$ per root. Use the value at $1$ for every slot that did get a root at $-1$. Dividing the product of these evaluations by $|P(1)|$ gives

$$
K\ge B^{(k-r)q}
=t^{qr(k-r)/(D-r)}\ge (2q)^{r(k-r)/k}.
$$

Here $t\ge2q$. For even $k$, the final exponent is $k/4$. For odd $k\ge3$ it is $(k^2-1)/(4k)\ge2k/9$.

## An upper bound from exchanging roots

First assume distinct objects. Choose an assignment maximizing the product $V$ of the distances between pairs **within** slots. A maximizing assignment exists because there are finitely many. We use it only for a worst-case guarantee. It need not minimize $K$.

### One exchange controls two slots

Take any two slot polynomials $f,g$. For each zero $a$ of $f$ and $b$ of $g$ write

$$
u_a=\frac{g(a)}{f'(a)},\qquad v_b=\frac{f(b)}{g'(b)}.
$$

Exchanging $a,b$ multiplies $V$ by $|u_a v_b|/|b-a|^2$. This follows by cancelling all distances that stay fixed. Maximality therefore gives $|u_a v_b|\le |b-a|^2$.

The partial fractions of the two monic quotients give the identity

$$
\frac{f(s)g(t)}{g(s)f(t)}
=1+\sum_{a,b}\frac{u_av_b}{b-a}
                \frac{s-t}{(s-b)(t-a)} .
$$

For verification, multiply $f(s)/g(s)=1+\sum_b v_b/(s-b)$ and $g(t)/f(t)=1+\sum_a u_a/(t-a)$. In the two single sums insert $1=-\sum_a u_a/(b-a)$ and $1=-\sum_b v_b/(a-b)$, respectively. These identities are just the same partial fractions evaluated at the zeros. Collect terms.

### Move just below the interval

For each slot choose a maximizer $x_j$ of $|P_j|$. Use $s_j=x_j-i/q^2$ with $i^2=-1$. Since all the objects are in the closed upper half-plane, this move increases every distance to a root. In particular $|P_j(s_j)|\ge\|P_j\|$.

Take $s=s_j$ and $t=s_\ell$ for the chosen pair of slots. Both denominators $|s-b|,|t-a|$ are at least $1/q^2$, while $|s-t|\le2$. Each term of the double sum has magnitude at most

$$
\frac{2|b-a|}{|s-b||t-a|}
\le 4q^2+4q^4,
$$

by going from $b$ to $s$ to $t$ to $a$. There are $q^2$ terms. Thus the absolute quotient $\rho_{j\ell}$ is at most $9q^6$.

### Control the full polynomial at those points

For any $s=x-ih$ with $x\in[-1,1]$, $h>0$, choose $w$ with $0<|w|<1$ and $s=(w+w^{-1})/2$. Such a root exists because the two solutions are reciprocal, and points on the unit circle map to real inputs. The function $w^D P((w+w^{-1})/2)$ is a polynomial bounded by $\|P\|$ on that circle. The maximum modulus principle gives $|P(s)|\le |w|^{-D}\|P\|$.

Write $|w|=e^{-v}$. The sum of the distances to the endpoints gives

$$
2\cosh v=|s-1|+|s+1|\le2+2h.
$$

The equality follows by writing $s\pm1=(w\pm1)^2/(2w)$. Since $\cosh v\ge1+v^2/2$, this proves $v\le\sqrt{2h}$. With $h=1/q^2$, every $|P(s_j)|$ is at most $e^{\sqrt2 k}\|P\|$.

### Multiply the pair comparisons

In the following identity all the evaluations at the wrong slot cancel.

$$
\left(\prod_j |P_j(s_j)|\right)^k
= \prod_j |P(s_j)| \prod_{j<\ell}\rho_{j\ell}.
$$

Taking the $k$th root and dividing by $\|P\|$ gives

$$
K\le e^{\sqrt2 k}(3q^3)^{k-1}\le(2q)^{4k}.
$$

Finally, perturb any repeated objects to distinct ones in the upper half-plane. Along a subsequence the assignment of the labels is constant. The coefficients and interval norms converge, and the limiting monic product has positive norm. This proves the same bound for repeated objects.

Together the bounds answer the order question. They also rule out a uniform estimate $D^A 2^{Bk}$ for the exact single product with fixed $A,B$, by taking $q=k$ and letting $k$ grow. They leave room for better algorithms that change the response, use sums of products or keep more information from each measurement.
