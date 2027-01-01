# From a graph to a contradiction in three dimensions

A list of triples and pairs may be impossible to colour and also impossible to draw with real directions. It is essential to tell the two failures apart. This page concerns the second failure.

Use a nonzero vector at each vertex, with adjacent vertices perpendicular and different vertices on different lines. Additional orthogonalities are allowed. An impossibility under these conditions also forbids the graph appearing inside any larger ray system.

## The simplest certificate uses four rays at a time

For unit representatives $u,v$ write $C_{uv}=(u\cdot v)^2$ and $S_{uv}=1-C_{uv}$. These are the squared cosine and squared sine of the angle between their lines. For distinct directions,

```math
 0\le C_{uv}<1,\qquad 0<S_{uv}\le 1 .
```


For a simple path of three edges $p-q-r-t$, make the middle two rays the first two axes. The vectors at its ends have the form $(0,a,b)$ and $(c,0,d)$. Only their third coordinates contribute to their dot product, so

```math
 \boxed{C_{pt}=S_{pr}S_{qt}.} \tag{1}
```

Both factors are positive. Thus the endpoints cannot be perpendicular, even if the input graph leaves their relationship unspecified. In particular a four-cycle is impossible. This is also immediate because two distinct lines have a unique common perpendicular.

Here is how a `P` certificate works. A row $(p,q,r,t,m)$ instructs us to take (1) to integer power $m$, allowing negative powers because the terms are positive. Multiply all the equations. Drop $S$ factors for input edges, where they equal 1. Move the right side to the left. The [checker](tools/check.py) verifies that every exponent remaining is nonnegative. At least one positive exponent is on a strictly subunit factor, either $C$ or an $S$ whose endpoints are themselves connected by a simple three-edge path. That makes the product strictly smaller than 1. The equations say it equals 1.

This is also valid in complex dimension three with squared absolute inner products. The [generator](src/polar.py) takes formal logarithms to find useful products by linear elimination and the simplex method. The [faster generator](src/product.cpp) finds weights by a separate implementation. The certificates need no logarithm evaluations, and no correctness assumption on the pivot choices or solver.

## Four exceptions in the main candidate lists

For the December [orders 25, 26 and 27](https://github.com/bwesterb/ks/tree/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/data), every record except four has such a product proof. Order 26 rows 102, 648, 991 and 992 instead use addition. Orthogonal projection gives these relations for a separate ray $z$.

```math
\begin{array}{ll}
B & C_{za}+C_{zb}+C_{zc}-1=0 \quad\text{for a basis }a,b,c,\\
E & 1-C_{za}-C_{zb}\ge 0\quad\text{for }a\perp b,\\
U & 1-C_{za}>0 .
\end{array}
```

The integer multipliers of inequalities are negative. After summation, the checker compares a nonpositive quantity to a polynomial with nonnegative coefficients in the $C$'s, after dropping the input zeros. Strictness on either side is enough. The optional `A+` notation also allows the path consequences $C_{pt}+C_{pr}+C_{qt}-1=C_{pr}C_{qt}\ge0$ and $1-C_{pt}-C_{pr}=S_{pr}C_{qt}\ge0$, with endpoints reversed if needed.

| Order | Records in the file | Isomorphism classes | Product | Additive |
|---:|---:|---:|---:|---:|
|25|31|31|31|0|
|26|1,067|1,039|1,063|4|
|27|524|514|524|0|
|Total|1,622|1,584|1,618|4|

There were 37 original outputs at order 25. The public file has 31 representatives. At the other two orders the table counts all rows, including equivalent graphs. [Independent enumeration of colourings](src/census.py) checks that these graphs really are uncolourable and square-free. The [geometric proofs](cert/geometry.jsonl) rule out every row. This says nothing about any candidates missing from the files.

## The seven library files

The [input index](tools/inputs.json) records exact hashes and row counts. Each row of the [catalogue](src/collect.py) gives a source, its one-based line number and a graph6 encoding. [A separate reader](tools/catalogue.py) compares the decoding to every original graph. File order inside this table agrees with the [proof file](cert/library/all.jsonl). The five middle files come from the [December data directory](https://github.com/bwesterb/ks/tree/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/data). The first is the [KS24 extended library](https://github.com/BrianLi009/KS24/blob/88c9702a0ca0af7f1a68601b3df40474f6854318/data/obstructions/libstarstar.txt).

| Source | Records | Four-cycle | Product | Signs | Coordinates or subgraph | Real examples |
|---|---:|---:|---:|---:|---:|---:|
|`libstarstar.txt`|1,107|80|839|162|26|0|
|`order25/unemb.txt`|11|0|6|4|1|0|
|`libE.txt`|1,655|0|1,041|429|185|0|
|`libE_lazyonly.txt`|144|0|74|50|20|0|
|`libx.txt`|14|0|9|4|1|0|
|`symmetric/unemb-z3.txt`|396|0|394|2|0|0|
|[Historical file](CORRECTIONS.md)|933|0|659|203|69|2|
|Total|4,260|80|3,022|854|302|2|

The last 302 exclusions include 150 coordinate proofs on the given graph, 144 on a vertex subset and eight explicit embeddings of earlier obstructions. These counts refer to records. Some files share graphs. The table is **not** the 7,257-record library used in later searches.

### Signs

The [sign checker](tools/sign_check.py) derives relations from the graph again. For a three-edge path the signed identity is

```math
 p\cdot t = [p,q,r][q,r,t],\qquad [a,b,c]=\det(a,b,c).
```

The determinant brackets are nonzero when two distinct arguments are perpendicular to the third. In a fan $a,b\perp i$ one has $a\times b=[a,b,i]i$. Taking the dot product of two such cross products gives

```math
 [a,b,i][c,d,j] (i\cdot j)-(a\cdot c)(b\cdot d)+(a\cdot d)(b\cdot c)=0 .
```

The checker also uses the alternating three-term determinant identity for four directions in a common plane, and expands the dot product of two perpendicular rays in a known basis.

For each identity remove terms known to vanish on edges. Use a sign test only when at least one term is forced to be nonzero. Among the remaining terms there must be a positive and a negative one. A scalar that could turn out to be zero can be given an arbitrary formal sign. The two genuinely opposite terms still suffice. This prevents a missing edge from silently being taken to imply a nonzero inner product.

Record a minus sign by a bit. Multiplication adds bits modulo two, and exchanging determinant arguments flips one bit. Two terms give a linear equation on these bits. Three terms give an alternative between two bit equations. Eliminate the linear relations and take both branches at every unresolved split specified by the certificate. Each leaf reaches a parity contradiction. The row order of [the generator](src/signs.py) is immaterial to this replay.

### Coordinate proofs

The [polynomial checker](tools/chart_check.py) starts two adjacent vertices on the first two axes. Every construction step is one of the following.

* With two assigned neighbours $u,v$, use $u\times v$. These directions are distinct, so the cross product is nonzero.
* With one assigned neighbour $u$, choose an already assigned $v\perp u$. Use $u\times v+t v$ for a fresh real parameter $t$. The only missing projective direction is $v$ itself, forbidden by distinctness.

This covers every possible embedding, including exceptional parameter values. A proof may exhibit a forced coincidence, a dot product that cannot vanish on a required edge, or consequences of several required equations. In the latter case the checker verifies each polynomial reduction or cancelled leading term with exact rational arithmetic. It only drops factors proved nonzero in any allowed embedding. Replacing a repeated factor by one copy in a vanishing product is valid over the reals. A vector can never be zero, two distinct rays cannot have zero cross product, and (1) supplies additional nonzero scalars.

The nonvanishing tests use divisibility into known nonzero expressions, sums of squares, quadratic discriminants, the univariate Sturm algorithm, and subdivision into boxes with nonnegative polynomial coefficients after a fractional linear change of variable. In the last test a nonzero constant coefficient gives strict positivity at every finite point. The boxes cover every sign choice, with even variables represented by their squares. No approximate root is used. The generator used symbolic computation to suggest factorizations. The replay expands and checks them with its own polynomial operations.

### A worked elimination

For line 79 of `libE_lazyonly.txt` the chart fixes 6 and 7 as the first two axes. There are two real parameters $a,b$, with $b\ne0$ by distinctness. The nonzero factors in the two remaining edge conditions cancel. For $X=a^2,Y=b^2$, the factors required to vanish are

```math
\begin{aligned}
 F&=2YX^2+(3Y^2+Y-1)X+Y^3+Y^2,\\
 G&=Y^2X^3+(2Y^3-3Y)X^2+(Y^4-Y^3-4Y^2-Y+1)X-Y^4-2Y^3-Y^2 .
\end{aligned}
```

If both vanish, the coefficient rows of $F,XF,X^2F,G,XG$ all annihilate $(1,X,X^2,X^3,X^4)^\mathsf{T}$. Their determinant has to be zero. Direct expansion gives, up to an overall sign,

```math
 Y^5(Y+1)^3\big[Y^3+(Y-1)^2\big].
```

This is strictly positive in magnitude for $Y>0$. The replay checks the two cancelled products and all 120 signed terms of this determinant.

## Replay

Run with Python 3 and assertions enabled. `tools/check.py` also checks the upper bound. The library run checks the two positive examples as real, never as obstructions.

~~~sh
python3 -B tools/check.py
python3 -B src/census.py
python3 -B tools/catalogue.py
python3 -B tools/lib_check.py cert/library/all.jsonl 4260
python3 -B tools/history.py
~~~
