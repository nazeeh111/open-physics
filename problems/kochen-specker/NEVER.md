# Exactly 20 rays are needed to forbid a mark

**Theorem.** In a set of at most 19 distinct real rays in dimension three, *every* specified ray can be marked in some Kochen–Specker colouring. At 20 rays this fails. The example is colourable, although a particular one of its rays must always be unmarked.

The example and the earlier, partly numerical lower-bound claim are from the [December project](https://github.com/bwesterb/ks/blob/059fe2580b754f2655e5fe9ece76b8d339e739ad/robot-research/notebook/21-the-covering-conjecture.md#5-types). The argument below uses a separate enumeration and exact checks. The large reduction comes from treating short logical contradictions as **upper bounds on coordinates**.

This is a computer-assisted proof. It needs the [arrangement census](CENSUS.md) only up to 18 rays, and the [four](FOUR.md) and [five](ANGLES.md) step inequalities. It needs no earlier unrestricted KS lower bound.

## 1. A smaller search problem

Call the specified ray $P$. Suppose a counterexample is smallest among all sets and choices of $P$ for which no colouring marks $P$. There is no need to assume it has any colouring.

Let $T$ count **only bases not containing $P$**. The other bases are automatically met if $P$ is marked. Every other ray belongs to one of the $T$ bases. Otherwise we could delete that ray, mark $P$ in the smaller set and restore the deleted ray unmarked.

**At least six bases are needed away from $P$.** There must be at least one. Choose a member $Q$ of that basis with $|P\cdot Q|\ge1/\sqrt3$, using unit representatives. If $T\le5$, marking $P,Q$ leaves at most four uncovered bases. By the [extension theorem](EXTENSION.md), failure must arise by at most four forced steps. But $1/3>0.31123$, contradicting the sharp four-step bound on the squared dot product.

Keep the edges of the $T$ bases, all pairs involving $P$ that are perpendicular, and the other perpendicularities **between rays that are both available when $P$ is marked**. The omitted pairs have a necessarily unmarked endpoint. The retained graph has no four-cycle and its triangles are precisely the listed $T$. For the latter assertion a triangle through $P$ would need an edge between two unavailable rays. If that edge lay in a listed basis, its two endpoints would have two distinct common perpendiculars.

The following degree bounds apply to this reduced graph.

* Any neighbour of $P$ has at least two basis partners as well.
* Any other ray in at least two bases has at least four distinct partners. A ray in just one basis requires another available neighbour outside it. Otherwise colour after deleting it. Restore it marked exactly if both partners are unmarked.
* The degree of $P$ is at least two. If it had no neighbour, a colouring on the smaller set could be extended by marking $P$. If it had only one, every colouring of the smaller set must mark that neighbour. A partner of the neighbour in a listed basis could never be marked in the smaller set, contrary to minimality. Every nonempty smaller set allows every specified mark by the choice of counterexample.

There is no assumption that $P$ occurs in any basis of the original set.

## 2. Bounding a coordinate by a short contradiction

For each vertex $v$ put $x_v=(P\cdot v)^2$, using unit vectors. In particular $x_P=1$. In a partial graph, temporarily mark $P,v$. A contradiction using just the edges and bases already present holds in every completion. The [reader](tools/zero.cpp) tries all sequences of at most five forced steps, stopping as soon as one works.

| Steps sufficient | Upper bound on $x_v$ |
|---:|---:|
|0, by a perpendicular pair|0|
|2|$1/9$|
|3|$1/5$|
|4|$28017/90000$|
|5|$49/100$|
|longer or unknown|1|

For two nonperpendicular seeds one step alone cannot suffice. The two-step bound follows from the [midpoint cap](ANGLES.md). A pair of perpendicular children of the seeds requires a cap radius of at least $45^\circ$.

Here is a derivation for three steps, following the [earlier angle work](https://github.com/bwesterb/ks/blob/9cad3ba7dc48b6aec63e068b31a2dbe49c45b851/robot-research/notebook/27-loose-bases-and-angles.md#4-the-angle-of-a-leaf). Write $a>1/\sqrt5$ for the seed dot and let a first child have dots $s,a/s$ to the seeds. The last two parent pairs use these three rays. All three dots are greater than $1/3$, so equal parent pairs are impossible. If the common parent is the child, the necessary [projection inequality](SPLIT.md#1-two-projections-from-the-same-pole) gives

```math
 (a+a/3)^3\le a(1-s^2)(1-a^2/s^2)\le a(1-a)^2,
```

impossible for $a>1/\sqrt5$. For either seed as common parent, write its dot to the child as $s$. The same inequality gives

```math
 \frac{a^2}{1-a^2}\le\frac{t^2(1-t)}{(t+1/3)^3}\le\frac14,\qquad t=s^2 .
```

The last function is maximized at $t=1/3$, as differentiation shows. This also gives a contradiction.

Start each coordinate in the interval from zero to its listed upper bound, with $x_P=1$. In every listed basis $u,v,w$, intersect the interval for $x_u$ with $1-x_v-x_w$, using interval bounds. For a perpendicular pair use $x_u+x_v\le1$. Repeat. An empty interval proves that even these necessary linear conditions cannot all hold. The arithmetic uses integer units of $1/90000$. The search and checker compute the bounds independently, in different orders. The search uses a slightly weaker four-step estimate of $2802/9000$.

## 3. What was checked

The input consists of 1,211 possible arrangements of the $T\ge6$ bases on up to 18 rays before adding $P$. Each is an unordered multiset of connected arrangements in the fixed [inventory](cert/basis26.sha256). The [search](src/zeroseed.cpp) receives [a list of these inputs](RUN.md). The reader reconstructs them independently, including all component repetitions and all triples of each record in the specified order.

It uses the [completion trace rules](COVER.md) for degree, ordered private partners, isolated triples, explicit markings and determinant signs. There are three changes.

1. Vertex zero is $P$. Every proposed colouring must include it. The isolated triples are placed last, in their original order. The degree requirement is two at $P$ and three elsewhere.
2. There are no plane or frame cutoffs. A new pair must have current distance at least four. No new pair outside the bases can be added at a neighbour of $P$, and no endpoint of a recorded extra pair away from $P$ can later become a neighbour of $P$. This follows from the reduced graph in Section 1.
3. The word `0xfffffffa` requests the coordinate contradiction in Section 2. The optional deletion hint at `0x90000000 + j` asks for direct failure after deleting vertex $j\ne0$. It is unused here.

The [replay](CHECKS.md#check-seedread2) has 5,462,798 words, including 1,293,416 determinant sign contradictions and 381,633 angle contradictions. It leaves 50 [graphs](RUN.md). Every one is checked directly against a record in the [algebraic certificate](cert/seed/leaves.jsonl.xz). Of these, 49 fail by [products of sines](GEOMETRY.md), and one by polynomial elimination over a real coordinate chart. These arguments remain valid if additional orthogonalities are allowed.

## 4. A hand proof for the exceptional graph

The exception is output 26, from arrangement 1,196. Number its vertices from zero, as in the file. Take 1, 2, 3 as the coordinate axes. Using orthogonality and rescaling, put

```math
 4=(0,1,a),\quad 6=(b,0,1),\quad 11=(1,c,0).
```

None of $a,b,c$ vanish, by distinctness from the axes. Direct cross products give representatives

```math
\begin{array}{c|rrr}
5&0&-a&1\\
7&1&0&-b\\
12&-c&1&0\\
8&1&ab&-b\\
9&-b(1+a^2)&a&-1\\
10&-ab&1+b^2&ab^2\\
14&b&bc&1\\
15&b^2c&-(1+b^2)&bc\\
16&1&c&-b(1+c^2)
\end{array}
```

The edge $9\perp11$ says $ac=b(1+a^2)$, giving $13=(c,-1,-a(1+c^2))$. Since $10\perp16$, substitution gives $1+b^2=a^2 b^2 c^2$. Also $10,16,13$ are all perpendicular to 17. Expanding their determinant and dividing by $1+c^2$ gives

```math
             a(1+b^2)+bc(a^2-1-b^2)=0.
```

Write $A=a^2,\ B=b^2,\ s=\sqrt{1+B}$. Then $B(1+A)=s$, and the determinant equation gives $A=s^2/(s+1)$. Consequently $s^3-s-1=0$ and $A=B=1/s$.

Choose signs of the axes making $a=b=h>0$; then $c=1+h^2$. Take $17=(h(c+1),h(c-1),1)$ and $18=13\times17$. The common perpendicular 0 to 5, 15 and 18 requires a zero determinant. Yet with $H=h^2$ the determinant with columns $5,15/c,18$ is

```math
                  -1-H^2-2H^3(1+c^2)<0 .
```

This proves impossibility without using the algebraic certificate.

## 5. Upper bound and replay

The [published coordinates](https://github.com/bwesterb/ks/blob/059fe2580b754f2655e5fe9ece76b8d339e739ad/robot-research/experiments/minimal/set20.json) use $t=\sqrt{\sqrt2-1}$. The [local copy](tools/example20.py) records each coordinate as four integer coefficients starting with the constant. The checker instead calculates with pairs in $\mathbb Q(\sqrt2)$, representing the coefficient of 1 and that of $t$. These are independent since the norm of $\sqrt2-1$ is negative and the norm of a square cannot be negative. The Gram determinant tests distinguish all 20 rays. The checker finds 38 edges and 11 bases. Ray 19 is never marked. It gives a colouring of the full set and one marking 19 after each deletion of a different ray.

Start with the [verified census files](CENSUS.md#replay). Use an assertion-enabled C++17 compiler with zlib and append `-lcrypto` to the compiler command on Linux. For the arithmetic checks supporting the angle inequalities, see [FOUR.md](FOUR.md) and [ANGLES.md](ANGLES.md).

~~~sh
c++ -O3 -std=c++17 tools/zero.cpp -lz -o scratch/zeroread
python3 -B tools/never.py
~~~

A separate [verification log](CHECKS.md#check-never19) records the combined check. This gives the precise first size at which a specified mark can be forbidden. An uncolourable set forbids every choice of a first mark, which is a stronger requirement.
