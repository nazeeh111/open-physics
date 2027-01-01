# When the answer is exactly 31

Fix an orthonormal coordinate frame. Call a ray **full** if all three coordinates are nonzero. Consider the following condition on the actual orthogonalities of the set.

> For every orthogonal pair of full rays, the three products of corresponding coordinates have absolute values proportional to 1, 1, 2 in some order.

Rescaling an individual representative cannot affect the condition. It says the two terms of the same sign in the dot product are equal. No condition is placed on pairs involving a coordinate zero.

**Theorem.** If a real three-dimensional Kochen–Specker set admits such a frame, it contains at least 31 rays. This is sharp. In particular 31 is the exact minimum for rays whose coordinates, up to scaling each ray, belong to

```math
  \{0\}\cup\{\pm 2^q:q\in\mathbb Q\}.
```

The exponents need no common bound. One may choose the frame separately for each set.

Consequently a system of 30 rays or fewer would, in **every** orthonormal frame, have to contain an orthogonal full pair in which the two terms of the same sign are unequal. The condition can be checked on each frame determined by a pair of rays. It is an obstruction, with no claim that every real system has such a frame.

## Why the family of powers fits

An equation between three such positive magnitudes has the form $2^a+2^b=2^c$. Choose a common denominator $d$ of the exponents. The polynomial $X^d-2$ is irreducible by Eisenstein's criterion at 2, so the first $d$ powers starting with 1 of $2^{1/d}$ are linearly independent over the rationals. Collecting the three terms by fractional part forces all three fractional parts to coincide. Upon division by the smaller summand we obtain $1+2^k=2^l$ with nonnegative integers $k,l$. If $k>0$, the left side is odd and greater than 1. Thus $k=0$ and $l=1$.

## Turning a continuum of coordinates into 133 vertices

Take an inclusion-minimal system inside the given set. Every ray lies in a basis, meaning a triple of pairwise orthogonal rays. Otherwise it could be deleted and then coloured zero. The product condition survives deletion.

First, **a full ray in a basis has two equal coordinate magnitudes**. Write $v=(x_1,x_2,x_3)$. Its possible full neighbours have representatives $T_i(v)$, with entries $1/x_j$ except for $-2/x_i$ at position $i$. A neighbour with a zero at $i$ has its other coordinates proportional to $(1/x_j,-1/x_k)$ where $j,k$ are the two remaining indices. Two distinct neighbours of this latter kind cannot be orthogonal. One of them is orthogonal to a full neighbour only when that neighbour is $T_i(v)$ and $|x_j|=|x_k|$. Finally, if the neighbours are $T_i(v),T_j(v)$, the three products for this pair are $-2/x_i^2,-2/x_j^2,1/x_k^2$. The hypothesis applied to this pair gives $|x_i|=|x_j|$.

Use residues modulo 5 as labels. For real $t=m+u$ with integer $m$ and $0\le u<1$, define

```math
 h(t)=m+\begin{cases}
 0 & u<1/2,\\
 3 & u=1/2,\\
 1 & u>1/2
 \end{cases}\pmod{5}.
```

This is rounding except at half-integers. The value 3 is the inverse of 2 modulo 5. Direct substitution gives $h(-t)=-h(t)$ and $h(t+k)=h(t)+k$ for every integer $k$. In particular $s+t\in\mathbb Z$ implies $h(s)+h(t)=s+t\pmod{5}$. No general additivity is needed.

For a ray, keep the positions and signs of its nonzero coordinates. Make the first nonzero entry positive. Label each nonzero position by $h$ of the base-two logarithm of its magnitude relative to the first nonzero magnitude. The first label is 0. For any two nonzero positions the difference of their labels equals $h$ of the logarithm of their ratio in absolute value. Indeed, with at most two distinct magnitudes there are only three possibilities for the two relative logarithms, namely $(0,t),(t,0)$, or $(t,t)$.

Join two labelled vertices by the following tests on their common nonzero positions. A product sign is the product of the two signs, and a product label is the sum of the two labels modulo 5.

* For no common position join them. For one common position leave them apart.
* For two common positions require opposite product signs and equal product labels.
* For three common positions require two products with the same sign and the same label, and an opposite-sign product whose label is one higher.

Every orthogonal pair maps to an edge. This follows from the product condition and the integer-sum property of $h$, using ratios of magnitudes between positions on each ray. For example the logarithms of the ratios at the larger and a smaller product add to 1. The graph has no loops, so every basis maps to a triangle. A valid colouring on the image would pull back even if several nonorthogonal rays had merged. Extra edges or triangles on the image cause no problem.

There are $3+3\cdot2\cdot5+4\cdot5^2=133$ possible vertices before using the equal-magnitude observation to reduce the list. Exactly 85 occur in triangles. Their graph has 246 edges and 50 triangles.

## The finite proof

The [independent checker](tools/check_five.py) constructs all 133 labels, finds all triangles, and keeps their union. It then proves that no subset of at most 30 of the 85 vertices is uncolourable. The input consists of [93 colourings](cert/mod5/covers.txt) and [a compressed list of proof steps](cert/mod5/proof.rup.xz).

To see why the finite problem suffices, suppose there were an inclusion-minimal uncolourable subset of size at most 30.

* Set one Boolean variable per vertex to indicate membership. Each triple and each edge also has a variable which we may set true exactly when all its vertices are present. The clauses use only the forward implication. Every chosen vertex needs a triple and at least three neighbours. A vertex with only its two basis partners as neighbours could always be coloured last.
* For each row of the colouring file the low bit of each digit marks a vertex. The high bit selects a subset. The checker verifies that the marked vertices are independent in the whole graph and hit all triangles on that subset. Our hypothetical uncolourable set would have to include some vertex outside the subset and all three vertices of at least one triangle missed by the marks. These give two clauses per row.
* A sequential counter rules out 31 selected vertices. Its variables are true when a prefix of the vertex list contains at least the specified number of chosen vertices. The forward clauses suffice to force the bound.

This yields 6,578 clauses on 2,496 Boolean variables. The checker adds 25,407 more clauses one at a time. To justify a clause it temporarily assumes every literal of that clause is false. Earlier clauses identified in the certificate then force single literals until a contradiction is reached. This is reverse unit propagation. Each new clause follows from the preceding ones. The last is empty, which proves impossibility. The proof can be checked with ordinary Python without installing a SAT solver.

The [31-ray witness](cert/upper.json) has integer coordinates drawn from $0,\pm1,\pm2$. The [second checker](tools/check.py) verifies its contradiction by six terminal branches. This attains the lower bound in both statements of the theorem.

Run from this directory with Python assertions enabled.

```sh
python3 -B tools/check_five.py
python3 -B tools/check.py --upper
```

## Integer coordinates through height three

A separate finite computation allows every integer from −3 through 3 in each coordinate. In particular the magnitude 3 is allowed even though it is not a rational power of two. The exact minimum here is again 31.

Divide the nonzero triples in this box by their greatest common divisor and make the first nonzero entry positive. There are 145 distinct rays. Repeatedly delete a ray lying in no basis or having fewer than three neighbours in the remaining graph. A smallest uncolourable subset cannot lose its first member at such a step, by the deletion argument of the finite proof.

The [graph calculation](tools/shellhost.py) leaves 97 rays, 282 pairs and 50 bases. The [height checker](tools/height.py) rebuilds the cardinality problem on these actual rays using the same clauses as above. It verifies [61 covering assignments](cert/height/h3.txt) and [8,204 reverse unit propagation steps](cert/height/h3.rup.xz) ending in a contradiction. The [log](CHECKS.md#check-height3) gives the counts. Run `python3 -B reproduce.py hosts` for this computation and the distinct five-label problem.
