# Tilting the entire height-four grid

**Computer-assisted theorem.** Choose any three linearly independent vectors $a,b,c$ in real three-dimensional space. Take any set of at most 31 distinct lines, each spanned by some

```math
i a+j b+k c,\qquad i,j,k\in\{-4,-3,\ldots,4\}.
```


If no Kochen–Specker marking exists, the set has 31 lines and is congruent to [Conway–Kochen's example](UPPER.md). Congruence here allows rotations and reflections. The three generating vectors can have any relative angles and lengths.

The important restriction is **one common frame** for all directions. Nothing in the proof says that arbitrary real configurations admit such a frame. This is a restricted minimum and classification.

## Where the continuous freedom goes

Let $A$ have columns $a,b,c$. In integer coordinates, perpendicularity is measured by the symmetric positive definite matrix $G=A^{\mathsf T}A$. Write $Q(v)=v^{\mathsf T}Gv$. Work on the 289 primitive directions of the [height-four cube](HEIGHT4.md), with the sign of each representative chosen to make its first nonzero coordinate positive. We seek $G$ only up to positive scale.

In an uncolourable subset take a smallest uncolourable subset, using all its perpendicular pairs and bases. Its graph is connected, since otherwise one component would suffice. Every ray lies in a basis and has at least three neighbours, as in the cube proof. There are [at least eleven bases](TEN.md), hence at least 33 occurrences on at most 31 rays. Some ray $x$ occurs in two bases, say

```math
(x,y,z),\qquad (x,u,v).
```


Their four other rays are distinct and belong to the same plane $L$, the perpendicular plane of $x$ for $G$. The plane is spanned by integer directions, so its ordinary normal is rational up to scale.

Two such pairs fix the shape of the inner product **within** $L$. One additional neighbour will fix its scale relative to $x$. The argument below uses the same test for all four rays, which makes the search smaller.

### An extra neighbour fixes a ratio

Write $e,f$ for one of the two ordered pairs in $L$, allowing either order. The ray $f$ has a neighbour $w$ other than $x,e$. Since the perpendicular plane of $f$ is spanned by $x,e$, write

```math
w=\alpha x+\beta e,\qquad \alpha\beta\ne0.
```


The ratio $\alpha/\beta$ is rational, found from two-dimensional minors. The perpendicular plane of $w$ contains $f$ and at least two other grid directions. Take its ordinary primitive normal $m$, so $m$ is parallel to $Gw$. Taking scalar products gives

```math
\frac{Q(e)}{Q(x)}
=\frac{\alpha}{\beta}\frac{m\cdot e}{m\cdot x}.
```


Both dot products are nonzero. Thus we can list the possible ratios by considering just the grid rays in the span of $x,e$ and the grid planes through $f$ containing at least three rays. Keep positive values only. The lists can include choices that will never extend. They cannot lose the choices of an actual minimum set.

## Two ways of reconstructing the metric

Both programs try a shared ray, its plane and every partition of four eligible plane directions into two pairs. Signed permutations allow $x$ to have nonnegative nondecreasing coordinates. Among transformations fixing that ray, one representative per plane orbit suffices. One program takes the least primitive normal and the other takes the greatest. These are symmetries of the grid, with the metric transformed at the same time.

### First calculation with a basis and its dual

The [first program](src/tilt.cpp) forms

```math
N=y\times z,\quad Y=z\times x,\quad Z=x\times y,\quad D=x\cdot N.
```


Here $D\ne0$. In the basis $x,y,z$, the last two coordinates of $u$ are $(Y\cdot u)/D,(Z\cdot u)/D$. Both are nonzero because $u$ is in $L$ and differs from $y,z$. The same holds for $v$. Since $u$ and $v$ are perpendicular,

```math
\frac{Q(z)}{Q(y)}
=-\frac{(Y\cdot u)(Y\cdot v)}{(Z\cdot u)(Z\cdot v)}
=\frac{r}{s}>0.
```


Try each $p/q=Q(y)/Q(x)$ in its list. Check the three other lists by substitution. With fractions reduced and denominators positive, the resulting matrix, up to its common factor, is

```math
G=qs\, NN^{\mathsf T}+ps\, YY^{\mathsf T}+pr\, ZZ^{\mathsf T}.
```


The integer comparisons use signed 64-bit arithmetic. A cross-product entry has magnitude at most 32, and a dot product of a grid vector with such a cross product has magnitude at most 384. Thus $p,q\le32\cdot384$ and $r,s\le384^2$. Even the numerators testing $u$ and $v$ are bounded by $2\cdot32\cdot384^5<2^{50}$. Each narrowing conversion for storing a matrix is checked.

### Second calculation by projection

The [second program](tools/tiltread.cpp) starts with a primitive normal $n$ of $L$ and drops any coordinate in which $n$ is nonzero. Write $\bar w$ for the other two coordinates of $w$. This chart is invertible on $L$. Compute a two-dimensional symmetric matrix $H$ by imposing

```math
\bar y^{\mathsf T}H\bar z=\bar u^{\mathsf T}H\bar v=0.
```


These two equations on the three entries of $H$ are independent. Indeed, the coefficient row for a pair is the coefficient vector of the product of the two linear forms with those directions as coefficients. Proportional products would have the same two linear factors, contrary to distinctness. Take the cross product of the rows and keep a positive definite representative.

Let $\Delta=n\cdot x$ and use the linear map $Pw=\Delta\bar w-(n\cdot w)\bar x$. It vanishes at $x$ and acts as the chart times $\Delta$ on $L$. Every possible metric therefore has the form, up to positive scale,

```math
G=nn^{\mathsf T}+\lambda P^{\mathsf T} H P,\qquad \lambda>0.
```


For each ordered pair $e,f$ and each extra neighbour and plane $w,m$ as above, try coordinate $j$ with $\bar e_j\ne0$. Because $Pw$ is a nonzero multiple of $\bar e$, the possible values are given by

```math
\lambda\,\bar e^{\mathsf T}H\bar e
=\frac{(m\cdot e)(n\cdot w)\bar e_j}{(m\cdot x)(Pw)_j}.
```


Intersect the four lists of positive values of $\lambda$. The calculation uses integer fractions. Entries of $H$ have magnitude at most 1,024, entries of $P$ at most 512, and $|(Pw)_j|\le3,072$. Hence the numerator and denominator of $\lambda$ are bounded by $384^2\cdot4$ and $384\cdot3072\cdot65536$. Clearing its denominator in $G$ gives entries below $2^{50}$ in magnitude. The drivers also enable the undefined-behaviour sanitizer.

## Removing impossible metrics

The first program constructs the full core for each distinct candidate. A ray $w$ has as its neighbours precisely the primitive grid points on the plane with normal $Gw$. Every plane containing at least three grid rays occurs among the spans of pairs, so the normal lookup is exhaustive. Remove rays that lack three neighbours or an incident basis. Try to colour the remaining core by choosing an unmet basis and branching on its still available members. A choice forbids all its neighbours. A colouring of the core colours any minimum counterexample inside it by restriction.

| First enumeration | Count |
|---|---:|
| Consistent local choices before deduplication | 3,349,407 |
| Distinct matrices after removing common factors | 2,071,605 |
| Empty core | 2,037,474 |
| Nonempty core with an explicit colouring found during search | 33,018 |
| Uncolourable core before using all grid symmetries | 1,113 |
| Distinct remaining matrices up to signed permutation | **116** |

The second program works from the shared ray outwards, keeping only the connected component reachable through directions with at least three neighbours. It checks all 3,349,407 local choices, including repetitions. In 3,164,968 the shared ray fails the iterative core tests. Another 169,517 have a marking on the surviving part. The 14,922 other choices give exactly the same [116 matrices](cert/skew4/list.txt). No minimum set can use a discarded component, because the shared ray was chosen in that connected minimum set.

## The last 116 cases

Each row of the list gives an index, the six entries $G_{11},G_{12},G_{13},G_{22},G_{23},G_{33}$, the counts of rays, edges and bases in the core, and a letter.

| Letter | Cases | Verification |
|---|---:|---|
| D |11| Diagonal metrics already in the [rectangular calculation](RECTANGULAR.md) |
| H |52| Isometric embedding of the core in the [ordinary height-four cube](HEIGHT4.md) |
| R |53| Individual membership formulas and 41,603 reverse unit propagation inferences |

For an embedding, use an orthogonal triple in the core whose squared lengths have square ratios. Scale it to integer vectors of equal length and check the heights after taking the three metric dot products. For equality cases use such frames in the other direction, checking all images of the 31 rays. The [membership clauses and marking argument](RECTANGULAR.md) apply unchanged to a general $G$. Only signed permutations preserving that $G$ are used to expand the masks.

The [last proof file](cert/skew4/exclusions.xz) is streamed in order of the R rows. Each section begins with its index, number of masks and number of proof lines, followed by those masks and lines. [Python](tools/oblique.py) and [C++](tools/gridread.cpp) rebuild the terminal graphs, isometries and formulas, and check the inferences independently. The three grid arguments together use 258,615 RUP inferences. No SAT solver is required to check them.

~~~sh
python3 -B reproduce.py area height4 rectangular tilted
~~~

The ordinary cube contains the displayed example. Every uncolourable set of at most 31 rays in any of the grids contains a minimum uncolourable subset of size 31 congruent to that example. There is no room for any other ray.
