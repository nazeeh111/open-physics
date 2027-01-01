# A smaller set would need more than ten percent imbalance

**Theorem.** In every orthonormal frame, a real Kochen–Specker set of at most 30 rays would have a perpendicular pair with all six coordinates nonzero for which the following holds. Of the three products in the dot product, take the two with the same sign. The larger absolute value exceeds the smaller by **more than ten percent**.

Equivalently, let $R$ denote that ratio, larger over smaller. Among Kochen–Specker sets admitting a frame with $R\le11/10$ on all such pairs, the minimum is **31**. The [Conway–Kochen example](UPPER.md) has $R=1$ throughout. Every 31-ray Kochen–Specker set admitting such a frame is congruent to Conway–Kochen.

The [first stability estimate](ROBUST.md) used a variable per ray. The improvement comes from using one variable per *pair* of mates. Counting which pairs can be linked also shortens the final error estimate.

## 1. Labels and their measured values

Take a minimal uncolourable subset. Every ray is in a basis. Call rays with three nonzero entries full and those with two planar. A basis consists of the axes, an axis with two planar rays, a planar ray with two full rays, or three full rays. Call the third kind mixed. Use base-two logarithms of absolute nonzero coordinates. A common shift of a ray's logs is irrelevant.

Use the assumed frame. Let $\epsilon=69/500$. This bounds $\log_2 R$ from above, since $11^{500}<10^{500}2^{69}$. We aim to replace the logs by labels which are half-integers. On a perpendicular pair, require these exact differences between the sums of the two label rows.

* Two nonzero products must have equal sums.
* For three nonzero products the sums must be a common translate of $0,0,1$, with the 1 at the product of opposite sign.

An empty common support needs no equation, and just one nonzero product is impossible. These conditions suffice by [the five-label theorem](FIVE.md) and [the equality check](EQUALITY.md). Indeed reduce the half-integers modulo five, using the inverse of two, and keep the original coordinate signs and zeros. The rows we construct have at most two distinct labels per ray. Subtracting the first nonzero label places them in the stated finite graph.

On each full perpendicular pair the true product logs, up to translation, have the form

```math
                d,\ -d,\ 1+\eta,\qquad
         |d|\le\epsilon/2,\quad 0\le\eta\le\epsilon^2/8 .
```

This is the [logarithmic estimate](ROBUST.md#logarithmic-coordinates). Thus a difference involving the odd position differs from its target by at most $\epsilon/2+\epsilon^2/8$. Every difference differs by at most $\epsilon$.

At a full ray choose an exceptional position $i$, writing the logs there and at the other two positions as $a,h,-h$ after translation. Use a label row $A,0,0$ in that same order. We distinguish fixed and variable labels. A variable has a real measured value during the estimates. We later replace the measured values by an exact simultaneous solution.

### Fixed rows

* An axis has just one zero label on its support. A planar ray used in a mixed basis has two equal labels. Its true log difference is at most $\epsilon/2$ in magnitude, because the projections of its two full mates on its coordinate plane are proportional and their like-sign products have log difference twice that magnitude. Give the same equal labels to its perpendicular planar mate if present.
* For a member of an all-full basis use the [all-full calculation](ROBUST.md#full-ray-in-an-all-full-basis). Its exceptional position is the odd position of the other two rays' product row. Put $A=-1$. Then $|a+1|\le3\epsilon/4+\epsilon^2/8$ and $|h|\le\epsilon/2$. The exceptional coordinate is uniquely smallest in absolute value. If this ray occurs in a mixed basis, the planar member must have zero at this same position. Otherwise the two full-ray coordinates required to have log difference at most $\epsilon/2$ would include the smallest and one of the other two. Their log difference is at least $1-5\epsilon/4-\epsilon^2/8>\epsilon/2$.
* For any other full ray occurring in more than one mixed basis put $A=0$. The zero positions of the planar members differ, since a full ray has only one normal in a given coordinate plane. Use either zero position as the exceptional one. Each of two different pairs of log entries differs by at most $\epsilon/2$. Hence $|h|\le\epsilon/4$ and $|a|\le3\epsilon/4$. The same bounds hold for **any** zero position supplied by such a basis.
* A full ray not yet treated belongs to a single mixed basis. If its full mate already has a fixed label, use $A=1-A_{\rm mate}$ at the zero position of the planar member. Using that position for both rays gives $a+a_{\rm mate}=1+\eta$, since the odd position is the zero position of the plane ray. Thus $|a-A|\le3\epsilon/4+\epsilon^2/4$, with $|h|\le\epsilon/4$. This step creates no new chain, since this ray belongs to only one basis.

In particular a difference of two entries on any fixed full ray has error at most $5\epsilon/4+\epsilon^2/4$.

### Variable rows

The remaining planar rays occur in disjoint pairs of mates on the same coordinate plane. Use one variable for the log difference in a fixed order of the two positions. The mate has the negative difference, exactly.

The remaining full rays likewise occur in disjoint pairs. Use the common exceptional position of each mixed pair, with labels $A=t$ and $A'=1-t$. For the measured value take $t=a-\eta/2$, so both exceptional errors are at most $\epsilon^2/16$. Both satisfy $|h|\le\epsilon/4$.

### How many variables?

For each all-full basis, record the unique pair of opposite open octants absent among its three rays. Two such bases with different omissions are disjoint. Indeed each member's exceptional position is uniquely determined. Its signs and that position determine the omitted signs by reversing the sign at the exceptional position. To see this, index the other two rays by their odd positions against the chosen one. Up to overall signs these give its other two single-coordinate reversals.

Write $c$ for the number of different omissions. For any octant pair absent from this list, marking its **closed** octants except the axes meets every basis except possibly the three axes together. Thus all axes must be present in this case. Mark one axis and clear its neighbours. To prevent a colouring there must be a mixed basis losing its marked planar member. That member has its zero at the chosen axis, with the prescribed other two signs. It is a fixed row. This is the same [octant argument](MIRRORS.md#2-rays-that-cannot-be-omitted) with the slopes left arbitrary.

For $c=0,1,2,3,4$ this counts at least $9,12,14,15,12$ fixed rays respectively. In the first case any fixed full ray requires at least three fixed full rays, since the first such ray must be in at least two mixed bases. Thus the number $W$ of pair variables is at most ten through order 30 and at most eleven through order 31. **When $W\ge10$, there is no fixed full ray.**

## 2. Three error bounds

Use these allowances for an equation at the measured values.

```math
    B=\epsilon/4+\epsilon^2/16,\quad
    C=\epsilon^2/4,\quad
    D=7\epsilon/4+3\epsilon^2/16 .
```

The first two are for two-variable equations, the last for one variable, called a pin. After substituting fixed labels every right side is an integer. An equation with no variables already holds. The total possible error is at most $4\epsilon<1$, so the integer residual vanishes.

* Between planar rays there is no error for variable differences. A pair of perpendicular planar rays in the set on the same support are each other's mates.
* Between a full and a planar ray, comparison of two positions costs at most $B$ if both are variable and the exceptional slot is used. This is the only two-variable case here. If the plane ray has zero at the exceptional position of a variable full ray, it is the unique planar normal there, already fixed by the mixed basis. A pin costs at most $5\epsilon/4+\epsilon^2/4$ when the full row is fixed, and at most $B+\epsilon/2$ when the planar row is fixed.
* Between full rays with the same exceptional position, compare the ordinary positions. Their measured label sums agree. The target cannot differ by one as the true sums differ by at most $2\epsilon$ and the target error is at most $\epsilon$. Thus the exceptional product is odd. Comparison with the mean of the two others requires $A+A'=1$. The two-variable error is at most $C$, including both measurement errors and $\eta$. With a fixed mate the pin costs at most $3\epsilon/4+7\epsilon^2/16$.
* For full rays with different exceptional positions $i,j$, compare each with the third position $k$. This gives at most one variable per comparison. Consider the pin on $i$. Its own row contributes at most $B$. The other row contributes the error in the difference of its ordinary slots. Except for a member of an all-full basis, this is at most $\epsilon/2$. Including the product error gives at most $B+\epsilon/2+\epsilon$. In the exceptional case the ordinary-slot error can reach $\epsilon$, but then $j$ has label $-1$. The required difference at $j,k$ must be $-1$ by the no-variable check. Thus the odd slot is $k$, reducing the product error to $\epsilon/2+\epsilon^2/8$. The total is at most $D$.

Every two-variable equation now has coefficients of absolute value one and uses two different variables. Within a single pair of mates the comparison is an identity. Distinct variables give at most one edge between them after repetitions are suppressed. Their two bases are either disjoint, allowing at most one contact, or have the same pole, in which case their mate pairs have no contacts. In the first case two contacts would give a four-cycle or a common normal already in both bases. The two-variable cost is at most $B$, and an edge joining two full pairs costs at most $C<B$. There is no edge joining two planar pairs.

## 3. Why error cannot accumulate

Form a graph with one vertex per variable and one edge per two-variable equation. A pin sets its variable to an integer. All pins at a vertex agree, since each has error at most $D<1/2$.

In a component with pins, set all pinned variables to these integers. From them grow a forest of shortest paths, assigning integers along the edges by the exact equations. Write $m$ for the number of unpinned vertices of this component. A vertex at distance $j$ from the pins has changed by at most $D+jB$.

If $m\ge2$, both ends of a non-tree edge have distance at most $m-1$. A shortest path of length $m$ would use **all** unpinned vertices, exactly one at each positive distance. The last one could only be adjacent to its predecessor, as the variable graph is simple. For $m=1$ an edge to a second pin has error at most $2D+2B$. If $m=0$ the error is at most $2D+B$.

For $m\ge2$, the residual at a non-tree edge is at most $2D+(2m-1)B$. At the largest length $2m-1$ with $m\ge3$, the two paths to the pins must meet, since otherwise they use $2m-2>m$ unpinned vertices. Together with the edge they give a closed walk of odd length from the same pin. At least one edge must join two full pairs, since a walk alternating between full and planar pairs could not have odd length. Thus at that length use $C$ in place of one $B$.

Here are the largest costs to check.

* For $W\le9$, or $W=10$ with at least two different pinned variables in the whole graph, $m\le8$. The bound is $2D+14B+C<1$ at $\epsilon=69/500$.
* The case of eleven variables with two or more pins needs one extra argument, given below.
* If $W\ge10$ and there is only one pinned variable, no fixed full ray exists. Two full variables of different exceptional positions would pin both. So the only pins come from a planar fixed row and cost at most $B+\epsilon/2$. Even with $m=10$ the cost $2(B+\epsilon/2)+19B$ is below one at $\epsilon=69/500$.

In all cases covered by these estimates, every integer residual vanishes.

For a component without pins, use both signed copies of each variable. Encode the equations as integer differences as in [the first proof](ROBUST.md#why-accumulated-error-cannot-change-an-integer). Every simple cycle costs at most $2WB<1$. Its integer sum vanishes. Integration along paths and antisymmetrisation therefore supply exact half-integer labels.

## 4. Eleven variables at order 31

Only $m=9$ with exactly two pinned variables remains. There are exactly nine fixed rays. They are the axes and one mixed-basis pole of each sign type on each plane. A pole means the planar ray in a mixed basis. There are no fixed full rays. Every pin is on a full pair, and the variable graph is bipartite between full pairs and planar pairs. Indeed a two-variable contact between two full pairs would require the same exceptional position, with the odd product there. Their ordinary sign ratios would agree, so their two poles would have the same sign type in the same plane. With exactly nine fixed rays this makes the poles identical, excluding such a contact.

Every unpinned vertex has at least two edges in this graph, **one for each actual ray in the pair**. Each ray must have a neighbour outside its unique basis, since a degree-two ray could be deleted and coloured last. At a planar ray the only perpendicular axis and the only perpendicular ray on that plane are its basis partners. A further neighbour must be full. At a variable full ray a further planar neighbour has nonzero entry at the exceptional position, by uniqueness of the planar normal at that position. Thus every further neighbour supplies a pin or a variable edge, and two rays of one pair cannot share a contact to another pair.

The walk from one pin along its tree path, over a non-tree edge and back to a pin along its tree path has even length, since pins are full. Length at most 14 costs at most $2D+14B<1$. So it suffices to consider length 16. Its endpoints at the non-tree edge have depths seven and eight. A shortest path to depth eight already uses eight unpinned vertices. We need a second vertex at depth seven since the edge is outside the tree. This accounts for all nine. Denote the unique full pairs at depths six and eight by $A,C_0$ and the planar pairs at depth seven by $P,Q$. These four form a four-cycle. The only possible neighbours of each of $P,Q$ are $A,C_0$, and the only possible neighbours of $C_0$ are $P,Q$. Consequently **each of the last three pairs uses both mates**.

### Different supports for the two planar pairs

Both supports must contain the exceptional positions of both full pairs. If the supports differ, these positions coincide, say at $i$. Write the supports as $i,j$ and $i,k$. Write the two true exceptional logs in pair $A$, in order of the contacts to $P,Q$, as $a,a'$, allowing the same mate twice. Use $c,c'$ for $C_0$. Within either full pair the ordinary logs are the same for the two mates, since the ordinary projections are proportional. Denote them by $h,-h$ and $l,-l$. The planar log differences are opposite at the two ends of each planar pair. Eliminating them gives the exact equations

```math
                    a-h+c-l=0,\qquad a'+h+c'+l=0 .
```

Since $c+c'=1+\eta_{C_0}$, using both mates at $A$ would give a strictly positive sum. Using the same mate would give $a=a'=-(1+\eta_{C_0})/2$. Its measured label differs from $-1/2$ by at most $\epsilon^2/8$, including both pair adjustments. But the assigned integer is within $D+6B$ of that measured label and

```math
                       D+6B+\epsilon^2/8<1/2 .
```

This too is impossible.

### Equal supports

Now $A$ also uses both mates, since a full ray has just one perpendicular planar ray on a given support. Name the exceptional labels on the full members used at $P$ by $x,y$. At $Q$ the labels are $1-x,1-y$. Compare slots in a single order on the common support. The exceptional slot at each full member is in that support. After the planar labels cancel, the two constraints become

```math
             x+\sigma y=0,\qquad (1-x)+\sigma(1-y)=0 ,
```

where $\sigma=1$ for equal exceptional positions and $-1$ otherwise. The same sign occurs in both equations. The plus case is impossible since the sum is two, while the four original errors total at most $4B<1$. The minus case consists of the same equation twice. Any three edges satisfied exactly in the four-cycle therefore enforce the last.

This proves both claims by the finite reduction. The [rational arithmetic checks](tools/tenth.py) include the numerical inequalities and test the label rules on the 31-ray example. Run `python3 -B reproduce.py tenth hosts` for those checks and the finite exclusions.
