# Twenty real bases cannot give a contradiction modulo three

**Theorem.** Take at most twenty distinct orthogonal triples of real rays in three dimensions. Whatever the number of rays, it is possible to put a value from $\{0,1,2\}$ on each ray so that the sum in every triple is $1$ modulo $3$.

A Kochen–Specker colouring would do this, but it has two more obligations. It must avoid the value $2$, and a perpendicular pair must never receive two marks. Thus this theorem excludes a particular kind of certificate of uncolourability. It also gives a geometric rejection test for abstract graphs, without a symmetry assumption.

The one computational premise is the [private-ray theorem](CORE.md) for at most 26 rays. The rest is proved below by hand. The key step uses the squared projections of three rays onto four others. It explains why an apparently promising 28-vertex construction cannot exist.

## A 28-vertex trap

Start with four distinguished rays. Ask for three bases through each, and let their 24 other slots be distinct. Ask that those 24 rays can also be partitioned into eight bases. There would be twenty bases. Summing the first twelve equations and subtracting the other eight gives

```math
3(x_1+x_2+x_3+x_4)=4.
```


Even an integer solution is impossible. But the **same cancellation** on orthogonal projectors forces the four distinguished rays to be body diagonals of a cube. The eight further bases would then give incompatible projections. Section 3 proves this, allowing some further identifications of the 24 slots as well.

## 1. Count the rays left after cancellation

Suppose a list has no solution modulo three. By linear elimination there is a combination of the equations with zero left side and nonzero right side over the field of three elements. Discard the equations with coefficient zero, and write the remaining coefficients as $+1$ and $-1$. Call the corresponding bases positive and negative. Write $p,m$ for their numbers, $t=p+m$ and $n$ for the number of rays in this smaller list. We have $t\le20$ and $p-m$ is not divisible by three.

Every ray occurs at least twice. Otherwise its coefficient could not cancel. Thus $n\ge27$ by [the private-ray theorem](CORE.md) and $n\le30$ by counting slots.

No ray can occur five times. If a ray occurs $r$ times it has $2r$ different partners. Each has another basis, giving two further rays. All $4r$ further rays are different from the original ray and its partners, and different from one another. Indeed a perpendicular pair has only one completing ray, and two different rays have at most one common perpendicular. Hence $1+6r\le n$.

A ray occurring twice has one occurrence of each sign. A ray occurring four times has two of each. A ray occurring three times has all its occurrences of the same sign. Call these last rays **centres**. Write $s$ for their number and $c$ for the number of rays occurring four times. Then

```math
s+2c=3t-2n\le6.
```


Reverse all signs if necessary so $p>m$. Counting slots with signs gives $p-m=s_+-s_-$, the difference of the numbers of positive and negative centres.

For a unit representative $u$ write $P_u=uu^\mathsf{T}$, the orthogonal projector onto its ray. In any orthonormal basis the three projectors add to the identity $I$. Applying the signed combination gives

```math
\sum_{u\ {\rm positive\ centre}}P_u
  =\frac{p-m}{3}I+\sum_{v\ {\rm negative\ centre}}P_v. \tag{1}
```


Its right side has rank three. In particular there are at least three positive centres. If $s\le3$, there would be exactly three positive centres and no negative one, contrary to the condition on $p-m$. So $s\ge4$. Now $3t\ge2\cdot27+4$ forces $t=20$. By parity $s$ is four or six. The possible pairs $(s_+,s_-)$ are

```math
(4,0),\quad(3,1),\quad(5,1),\quad(4,2).
```


## 2. Three perpendiculars to three specified rays

Here is a calculation used in both four-centre cases. Let $a,b,c$ be three unit vectors with pairwise absolute inner products $1/3$. They are independent, for their Gram matrix is strictly diagonally dominant. Seek an orthonormal basis $u,v,w$ with

```math
a\perp u,\qquad b\perp v,\qquad c\perp w.
```


In these coordinates their squared components have the form

```math
\begin{array}{c|ccc}
 &u&v&w\\\hline
 a&0&x&1-x\\
 b&1-y&0&y\\
 c&z&1-z&0
\end{array}
```


Each pair of rows has just one common position. Therefore

```math
(1-x)y=(1-y)z=(1-z)x=1/9.
```


The map $x\mapsto1/(9(1-x))$ is strictly increasing on $(0,1)$. It cannot have a nonconstant three-cycle. Thus $x=y=z$ and the two possible values are

```math
\alpha=\frac{3+\sqrt5}{6},\qquad \beta=\frac{3-\sqrt5}{6}.
```


There are at most **two** bases for a given set of three normals. For each value, the signs in any one column are determined up to simultaneous reversal by the corresponding inner product of the fixed representatives. Since $a,b,c$ span space, this determines the three lines. Ordering the normals merely names the corresponding basis members.

## 3. Four centres

**All four positive.** Equation (1) says the four projectors sum to $4I/3$. Their Gram matrix is $4/3$ times a rank-three orthogonal projection in four dimensions. Its kernel has a unit generator whose four coordinates all have absolute value $1/2$, by the diagonal entries. Hence every two centres have absolute inner product $1/3$.

Here $p=12,m=8$. The twelve positive centre occurrences occupy twelve different bases. Every negative basis consists entirely of rays each perpendicular to some centre, since each noncentre also occurs in a positive basis. They must use three different centres. If two members were perpendicular to the same centre, the third would be that centre and could not occur in a negative basis.

By Section 2, the squared inner products of each such ray with the three chosen centres are $0,\alpha,\beta$ in some order. The fourth value must be $1/3$, since the sum is $4/3$. This holds for every noncentre.

Take a positive basis $D,u,v$ with centre $D$. The unique zero of each of $u,v$ is at $D$. Choose another centre at which $u$ has value $\alpha$. There $v$ contributes at least $\beta$, so the two contribute at least one. Yet $D$ contributes $1/9$ in this same direction. A basis contributes exactly one in total. This rules out the 28-vertex trap, even if a noncentre occurs four times.

**Three positive and one negative.** Write $D$ for the negative centre and $V$ for the matrix of the three positive unit columns. Then $VV^\mathsf{T}=(2/3)I+P_D$. Thus $V^\mathsf{T}V=(2/3)I+zz^\mathsf{T}$ with $z$ a unit vector, and $z_i^2=1/3$ for each $i$. The three positives have pairwise absolute inner products $1/3$. Also $V^\mathsf{T}D$ is a multiple of $z$ of squared length $5/3$, so each positive has squared inner product $5/9$ with $D$. No two centres are perpendicular.

There are eleven positive and nine negative bases. Nine positive bases contain centres, giving eighteen noncentre slots. At each noncentre match its positive occurrences bijectively with its negative occurrences. The three negative bases through $D$ receive at most three of the eighteen slots. For each positive centre there is only one possible common perpendicular with $D$, and it occurs in just one basis with each of them.

So the six other negative bases receive at least fifteen of these slots. At least three bases receive three each, since two full and four partial bases could take at most fourteen. In each full one the three slots must come from different positive centres by the same common-perpendicular argument. Section 2 allows only two such bases.

## 4. Six centres and the contact count

Here $s=6$ forces $c=0,n=27$. Every noncentre occurs in exactly one positive and one negative basis. Think of its two occurrences as joining these two bases. On each side draw a graph on the centres of that sign, joining two if they lie in one of the bases on that side.

No positive basis contains three centres. If it did, subtract $I$ from (1). In the five-positive case the two remaining positive projectors would sum to a positive definite matrix. In the four-positive case the one remaining projector would be negative on the common perpendicular of the two negative centres. Both are impossible.

Consequently the positive graph has no triangle. Three pairwise perpendicular centres would have to complete each other's pairs in the listed bases. There is no four-cycle, since opposite rays would have two common perpendiculars. Write $e$ for the number of positive edges. Of the $p$ positive bases, exactly

```math
p-3s_++e
```


contain no centre. Call such a basis empty on its side. A positive centre of degree $d$ has $3-d$ bases in which it is the only centre.

We will use three rules.

1. A negative centre of degree $d$ has $6-d$ noncentre partners. These go to $6-d$ **different** positive bases. Two in one basis would force the negative centre itself into it. Among those bases a given positive centre can occur at most once, by uniqueness of the common perpendicular. In particular $6-d$ is at most the number of empty positive bases plus $s_+$. At equality all empty positive bases occur, and each other basis used has just one centre, each positive centre being used once.
2. In an empty negative basis inspect the positive bases of its three members. Centres on different members must be distinct and nonadjacent. An equality would put the centre in the negative basis. An adjacency would give a four-cycle. If all three positive bases have centres, choosing one from each gives three independent vertices.
3. If the two negative centres are adjacent, a positive basis can meet both of their groups of partners only by **one and the same** noncentre. Two distinct partners in the positive basis would again give a four-cycle. The one common partner is the third ray in the basis containing the two negative centres.

## 5. Five positive centres and one negative

Here $p=12,m=8$. There are $e-3$ empty positive bases. Rule 1 gives $6\le e-3+5$, so $e\ge4$. A graph on five vertices without triangles or four-cycles, and of maximum degree three, is then a tree or a five-cycle.

For a tree $e=4$ and Rule 1 is tight. Each positive centre needs a basis in which it is the only centre. The tree thus has no vertex of degree three, so it is a five-vertex path. Of the five empty negative bases, at most two receive a member from the one empty positive basis, since one of its three slots already goes to the negative centre's group. Each of the other three negative bases needs three independent vertices. The only independent triple on the path is vertices $1,3,5$ in path order. The middle vertex has just one basis in which it is the only centre, and its two noncentre slots cannot supply all three bases. Adding a second centre to one of those positive bases cannot help, because replacing the first choice by the second would give a different independent triple.

For a five-cycle let the positive unit vectors be $u_i$, with consecutive indices perpendicular, taken modulo five. Put $c_i=u_i\cdot D$ for the negative centre $D$. Taking matrix elements of (1) between two nonconsecutive members gives

```math
\tfrac23 (u_i\cdot u_{i+2})=c_i c_{i+2}.
```


Indeed only the two named positive centres contribute on the left of (1). Neither side vanishes, since a perpendicular chord would make a triangle. Between consecutive members we instead obtain

```math
c_i c_{i+1}=(u_i\cdot u_{i+3})(u_{i+3}\cdot u_{i+1})
           =\tfrac94 c_i c_{i+1}c_{i+3}^2.
```


Thus every $c_i^2=4/9$, totalling $20/9$. Taking the matrix element at $D$ in (1) gives $7/3$ instead.

## 6. Four positive centres and two negative

Here $p=11,m=9$. There are $e-1$ empty positive bases, and $e\le3$ by the absence of triangles and four-cycles.

**The negative centres are not joined.** Rule 1 requires $6\le e-1+4$. Thus $e=3$ and the positive graph is a tree. Each positive centre needs a basis in which it is the sole centre, so this tree is a path. Each negative centre uses a slot in each of the two empty positive bases. Only two slots in those bases remain, yet there are three empty negative bases. One of them needs an independent triple on the four-vertex path, which is impossible.

**The negative centres are joined.** Now $5\le e-1+4$, so $e\ge2$. The sum of the four positive projectors has eigenvalues $5/3,5/3,2/3$ by (1). Two disjoint positive edges are impossible. Each perpendicular pair contributes the projection onto its plane. The two planes meet, which would give an eigenvalue of two. A star with three edges is also impossible. Its centre would be an eigenvector of eigenvalue one.

Only two adjacent edges remain. Rule 1 is tight. Both negative centres must use the one empty positive basis and also the unique positive basis in which the degree-two vertex is the sole centre. By Rule 3 these two positive bases would have to contain the very same noncentre. It belongs to only one positive basis.

This finishes the proof. For any proposed list with twenty or fewer bases, failure of the equations modulo three already certifies that its rays cannot all be realised over the reals. A successful test by itself says nothing about the existence of a Kochen–Specker colouring.

## Reproducing the example

Run `python3 -B tools/mod3.py`. The [short checker](tools/mod3.py) uses four labellings of **one** abstract graph encountered in a search with half-turn symmetry. It verifies the relabellings on all 60 edges. The graph has 28 vertices and 20 triangles. Its [three-edge path sign equations](tools/sparse.py) are consistent. Both the projector argument in Section 3 and the [stronger sign test with cross products](GEOMETRY.md#signs) exclude it. Dropping any one of the twenty basis equations restores consistency modulo three.

To decode a graph, number seven blocks from 0 to 6. Within each block label four vertices 0 to 3. Read the digits in the order $(0,0),(0,1),\ldots,(0,6),(1,1),\ldots,(6,6)$ of the pairs of blocks. Zero means no edges. For a digit $d$ other than zero, join label $k$ of the first block to label $k\mathbin{\mathrm{XOR}}d$ of the second block. This flips precisely the bits of $k$ where $d$ has a one. Thus a 2 exchanges 0 with 2 and 1 with 3.

The checker also constructs modular solutions for the [27-ray family](CORE.md) and for [Conway–Kochen](UPPER.md). In the latter case there is no genuine colouring. These examples are tests of the computation. The argument in Sections 1 to 6 covers arbitrary lists.
