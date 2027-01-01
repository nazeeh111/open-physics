# Six bases away from a plane containing no right angle

**Theorem.** In a Kochen–Specker set of at most **31** distinct real rays, every plane through the origin that contains no perpendicular pair of the set misses at least six bases. Here a plane misses a basis if none of its three rays lies in the plane.

The proof uses two earlier computer-assisted statements. [Ten required bases always admit a colouring](TEN.md). Furthermore, [seven bases allow a prescribed mark](SEVEN.md). The rest of the argument is short.

## Two marks we can avoid

In a set with at most seven bases one can leave *any two specified rays* unmarked. Take their common perpendicular, adding it if necessary, and prescribe a mark there. Any new basis contains that ray. Thus at most seven bases avoid it, and the assertion follows from the second statement. For just one ray to avoid, use any normal to it. The same reasoning gives a [cardinality version](OVERLAP.md).

## What a plane missing only five bases would look like

Suppose there is a counterexample. Keep the plane and reduce the set until removing any ray would make it colourable. Every remaining ray belongs to a basis. The plane still has no perpendicular pair and misses at most five bases. Denote its normal by $p$. The normal cannot belong to the reduced set, since a basis through it would put a perpendicular pair in the plane.

Look along $p$. Every basis avoiding the plane projects to three nonzero directions, distinct even modulo a quarter turn. Indeed two parallel projections would put $p$ in the span of two members, making the third lie in the plane. Two orthogonal projections could not cancel the product of the nonzero components along $p$.

In any frame with one axis $p$, at least four bases must miss *all* three coordinate planes by the [closed-octant argument](TEN.md#1-how-many-extra-pairs-could-ten-bases-have). This frame can never be a listed basis. Turning it until one of the projected directions hits a seam shows there must be at least five bases avoiding our plane. If two different bases had projected directions equal modulo a quarter turn, a single turn would make both touch a coordinate plane, leaving at most three missed. Thus there are exactly five bases off the plane, with **15 distinct projected directions modulo a quarter turn**. In particular the five bases are disjoint. Call their union $A$.

## The bases that meet the plane

Every remaining basis contains exactly one plane ray $t$. Call the other two rays its partners. There are three useful restrictions.

1. A ray of $A$ can be perpendicular to at most one plane ray. Two distinct plane rays have only $p$ as their common perpendicular.
2. A plane ray can be perpendicular to at most one ray of $A$. Otherwise two different projections from the fifteen would lie on the same line.
3. A partner outside $A$ belongs to no other basis. It cannot belong to a second basis at $t$, as the third ray of an orthogonal pair is unique. It cannot belong to a basis through another plane ray by the first argument. Every neighbour of $t$ outside $A$ must be one of its partners by the same reasoning.

If $t$ has no neighbour in $A$, delete it and its partners, colour the smaller set, and restore just $t$ marked. This contradicts minimality. Write $x$ for its one neighbour in $A$.

Suppose $x$ occurs in a basis with $t$, say $t,x,y$. Delete $y$, which has no other basis. In a colouring of the remaining set, if $x$ is marked, restore $y$ unmarked. If $x$ is unmarked, choose $t$, clear all its other partners and restore $y$ unmarked. Those other partners have no basis except their own one through $t$. The only possible marked neighbours of $t$ were among the partners just cleared. This also contradicts minimality.

It follows that each plane ray $t$ lies in a group of $q_t\ge1$ bases, with all $2q_t$ partners private to those bases. Its only other neighbour is a single ray $x$ of $A$. This describes incidence with $t$ exactly. There may be other perpendicularities between partners in different groups.

## The count

Let $h$ count the plane rays and $q=\sum_t q_t$. The numbers of rays and bases are

```math
                     n=15+h+2q,\qquad T=5+q .
```

Thus $q\ge6$ by the ten-base result, and $h+2q\le16$.

Remove the two largest groups entirely, or the only group if there is just one. At most two group bases remain. Indeed, $h\le4$. For three or four groups one must have $q=6$, and the largest two positive parts in a partition of six into three or four parts sum to at least four. For one or two groups none remain.

The smaller set has at most seven bases. Colour it leaving the one or two attachment rays $x$ of the removed groups unmarked. Restore each removed plane ray marked, and all its partners unmarked. This works because the plane rays are pairwise nonperpendicular. Any additional perpendicularities of their partners have an unmarked endpoint. This contradiction proves the theorem.

The [small check](tools/avoid.py) lists all [13 numerical cases](CHECKS.md#check-avoid) as a cross-check. The inequalities above do not require that enumeration.

~~~sh
python3 -B tools/avoid.py
~~~
