# How a forbidden mark can be shared

Let $W$ be the unique [20-ray obstruction](TWENTY.md) and let $p$ be its permanently unmarked ray. Put $D=W\setminus\{p\}$. In the labels used in that proof, $p=19$. The distinction between $D$ and $W$ matters for counting the rays needed by a construction.

## Leaving a whole plane unmarked

**Theorem.** Let $H$ be a plane through the origin. Every set of at most 18 real rays has a colouring leaving *all* its rays in $H$ unmarked. At size 19 the only exception, up to orthogonal transformations, is $D$ with $H=p^\perp$. Even in that case any prescribed three of its four rays in $H$ can be left unmarked together.

To prove this, adjoin the normal to the plane and ask to mark it. All its neighbours are then unmarked. Any new basis contains the normal and is already met. Conversely, if the normal was absent, a colouring that avoids the plane extends by marking the normal. When the normal already belongs to the original set, the [through-19 theorem](NEVER.md) applies directly. Thus failure requires 20 distinct rays after the addition. The [equality classification](TWENTY.md) gives exactly $W$ and its unique forbidden mark.

In $D$ the plane contains 8, 10, 15 and 18. Here is a colouring meeting that plane only at the indicated ray. An entry is the complete set of marks.

| Sole mark in the plane | Marks |
|---:|:---|
|8|0, 5, 8, 11, 13, 16|
|10|0, 6, 7, 10, 12, 14|
|15|0, 5, 7, 12, 14, 15|
|18|0, 5, 7, 12, 13, 18|

Consequently **any two specified rays on at most 19 rays can be omitted simultaneously**. Just take the plane that they span. Three specified rays also work if they lie in a plane. Coplanarity is necessary for the statement about triples because a basis cannot be left unmarked.

The same normal argument and [the seven-base proof](SEVEN.md) leave any plane unmarked whenever the original set has at most seven bases. The number of rays is then unrestricted.

## Two copies of the whole obstruction

**Theorem.** A KS set on at most 31 rays cannot contain two distinct copies of $W$.

First fix one copy. A second copy must have at least $40-31=9$ rays in common with the first. A nonidentity orthogonal action on lines fixes at most a plane and one more line. Indeed a fixed line gives a real eigenvector of eigenvalue $1$ or $-1$. The dimensions of the two orthogonal eigenspaces sum to at most three, and a three-dimensional eigenspace acts trivially on lines. A plane contains at most five rays of $W$, checked by spanning it with every pair. Thus any distinct copy with the required overlap moves a matched ray to a different label.

For each pair of representatives put

```math
 c(i,j)=\frac{(v_i\cdot v_j)^2}{(v_i\cdot v_i)(v_j\cdot v_j)} .
```

The 400 entries take just 80 different values including the diagonal. In a partial matching, sending $i$ to $j$ restricts a later match $k\mapsto l$ to $l\ne j$ with $c(i,k)=c(j,l)$. The [exact search](tools/overlap20.py) chooses a source with few remaining images, tries each image, then tries omitting that source. It stops if the size target is impossible or if every possible match is pointwise fixed. It uses the quartic field from the [witness proof](NEVER.md#5-upper-bound-and-replay). In 1,897 calls it finds 25 nonidentity partial matches of size nine, two of size ten and none larger.

A [separate calculation](src/overlap20.py) reduces the quartic relation modulo a prime and maps its root to a solution in that prime field. It checks the denominators before using them. A matching gives a clique in a graph whose 400 vertices are possible source-image pairs. Listing maximal cliques is a separate check on the search. Reduction can create unwanted equalities, so the actual placements are always checked in characteristic zero.

### Restoring signs and distances

A match of squared cosines is only necessary. Take an independent triple of source representatives $u,v,w$ in the matching with $u\cdot v\ne0$, $u\cdot w\ne0$. The search finds one in every case. Write $x,y,z$ for the proposed images as lines, represented by vectors. A similarity sending $u$ to $x$ must send $v$ to

```math
 y\,\frac{(x\cdot x)(u\cdot v)}{(u\cdot u)(x\cdot y)}
```

and likewise for $w$. This follows by preserving dot products up to the common squared scale. Check the six Gram entries, extend linearly using the source basis, and count *all* matches under the resulting map. The checker clears denominators in these operations.

Exactly two placements remain after fixing the first copy. Each shares ten rays and produces a union of size 30 with 63 perpendicular pairs and 17 bases. Each admits 43 different choices of marks on rays in bases. For an extended example with 31 rays there is room for only one more ray. If it is outside every basis, leave it unmarked. Otherwise it has to be the cross product of an existing perpendicular pair. There are twelve distinct new directions to test in each union. The [calculation](CHECKS.md#check-overlap-final) finds a colouring every time.

This restricts one proposed method for building small KS sets. It leaves open constructions with just one copy, and sets containing no such copy.

## Replay

~~~sh
python3 -B tools/overlap20.py
python3 -B src/overlap20.py 9
~~~

The first command is sufficient after the [20-ray classification](TWENTY.md). The second gives the modular cross-check, whose eight maximal cliques include the identity on all twenty indices.
