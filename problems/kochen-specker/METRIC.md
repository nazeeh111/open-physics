# Five perpendicular pairs determine the metric

Suppose that a finite list of directions in real three-dimensional space becomes a Kochen–Specker set after applying some invertible linear map $A$. Think of the original directions as coordinates written on a grid whose angles and lengths are unknown. The new notion of perpendicularity is given by $G=A^{\mathsf T}A$.

**Theorem.** Among all real symmetric matrices, the equations

```math
v^{\mathsf T} S w=0\qquad\text{whenever }v^{\mathsf T}G w=0
```


have a one-dimensional solution space. Five of the perpendicular pairs suffice. When there are at most 32 rays, one can always find five such pairs using just **seven rays**.

The first statement has no bound on the size or coordinates of the set. It concerns a fixed configuration of projective points. Changing the configuration while preserving its graph is a different problem.

## A one-line obstruction to a second metric

Pass to a smallest uncolourable subset, preserving every perpendicularity in it. Every ray has two linearly independent perpendicular neighbours, since it must be in a basis. In the transformed coordinates put $H=A^{-\mathsf T}SA^{-1}$. For any ray $p$ in the subset, $Hp$ is perpendicular to the two neighbours of $p$. Therefore **every ray in the subset is an eigenvector of $H$**.

If a real symmetric three-by-three matrix is nonscalar it has a simple eigenvalue. Every orthogonal basis made of eigenvectors must contain its unique eigenline. Mark that line alone. This would give a colouring, a contradiction. Hence $H$ is scalar and $S$ is proportional to $G$. Symmetric matrices here have six independent entries, so the edge equations have rank five.

In particular any projective change of coordinates preserving the perpendicularities of a KS configuration in Euclidean space is induced by an orthogonal transformation up to scale.

## Finding the five pairs locally

By [the ten-basis bound](TEN.md), a smallest uncolourable subset has at least 33 basis occurrences. With at most 32 rays we can pick two bases $(x,y,z)$ and $(x,u,v)$ sharing a ray. The degree bound gives $z$ a neighbour $w$ outside the first basis. Pick a neighbour $k$ of $w$ different from $z$.

Work in the basis $x,y,z$. Requiring $x,y,z$ to be pairwise perpendicular gives three equations, so a candidate matrix is diagonal in this basis. The two other pairs give the remaining two equations.

* Both $u,v$ are in the span of $y,z$ with both coefficients nonzero. The equation $u\perp v$ fixes the ratio of the last two diagonal entries.
* The direction $w$ is in the span of $x,y$ with both coefficients nonzero. Because $k$ is perpendicular to $w$ and differs from $z$, its coordinates along $x$ and $y$ are both nonzero. The equation $w\perp k$ fixes the ratio of the first two entries.

The two ratios exist for the given positive definite matrix. The same two equations constrain arbitrary symmetric solutions, even if singular solutions are allowed. These seven rays are distinct. In particular $w$ has a nonzero inner product with each of $x,y,u,v$, and $k$ is neither $w$ nor $z$.

As a small example, use the frame $(1,0,0),(-1,1,0),(0,0,1)$. The coordinates of an ordinary vector $(a,b,c)$ in this frame are $(a+b,b,c)$. The [31-ray example](UPPER.md) now has height three. Taking the original three axes in reverse order, then $(1,1,0),(1,-1,0),(0,1,1),(0,1,-1)$, and applying this coordinate change gives the seven directions above. Their five equations recover

```math
G=\begin{pmatrix}1&-1&0\\-1&2&0\\0&0&1\end{pmatrix}
```


up to scale.

## A finite enumeration for any integer height

If the original directions have integer representatives of height at most $h$, write the six coefficients of the equation for $v,w$ in upper triangular order. The three diagonal coefficients are bounded in magnitude by $h^2$ and the three off-diagonal ones by $2h^2$. The squared norm of each coefficient row is at most $15h^4$.

The six alternating five-by-five minors of five independent rows give a nonzero integer vector in the kernel. Choose its sign for positive definiteness and divide by the common factor. Hadamard's determinant bound now gives

```math
\max_{i,j}|G_{ij}|\ \le\ 15^{5/2} h^{10}.
```


At height four this is strictly below $2^{30}$. Thus any fixed finite grid has only finitely many possible metrics for a KS subset, up to positive scale. [The actual enumeration](TILTED.md) uses the two overlapping bases to avoid trying all five-edge selections.

## A restriction on conjugates

The same rank argument works if all coordinates lie in a subfield $K$ of the reals. Normalize $G_{11}=1$. Solving the five linear equations gives $G$ over $K$. For every embedding of $K$ into the reals the resulting matrix is positive definite.

Indeed its determinant and all the squared norms of the given rays remain nonzero. If the matrix became indefinite, one sign of its quadratic form would occur just once on each orthogonal basis, by the law of inertia. Mark every ray of that sign. No two of them could be perpendicular, since otherwise their plane would be definite of that sign. This again gives a colouring. Negative definiteness is excluded by the normalization.

Consequently every squared cosine is in $K$, and its value at every real embedding is a squared cosine for the same labelled graph. Nonzero inner products and distinctness are preserved by injectivity. See also the [rational-placement discussion](https://github.com/bwesterb/ks/blob/3ff7d75c86d19e4c1286535ecb9b76e94bfea406/robot-research/math-model/fields/049i-rational-placements.md) for the result over the intrinsic angle field and the separate question of rational realizability.

The [exact test](tools/metric.py) recovers the metric from the seven-ray example and from overlapping basis pairs in the 116 surviving grids. It also checks a repeated equation and a changed perpendicularity as negative controls. The proof above does not depend on these numerical tests.

~~~sh
python3 -B tools/metric.py
~~~
