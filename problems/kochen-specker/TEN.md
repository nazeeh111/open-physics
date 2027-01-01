# Eleven required bases without enumerating graphs

**Theorem.** Given any ten orthogonal triples of real rays in three dimensions, one can mark one ray of each triple without marking any perpendicular pair. This holds with all pair constraints in force, including those in other orthogonal triples whose coverage is optional.

In particular every Kochen–Specker set needs at least eleven triples as explicit exactly-one requirements. It is insufficient simply to count how many triples exist in the set. The distinction matters for the [question about required bases](https://github.com/bwesterb/ks/blob/4b0c4a5f8c7be065b7001def3904ccd61c4b4e0e/robot-research/notebook/26-what-a-base-does.md#3-the-bases-that-are-needed) raised on 28 December.

Here a basis is an unordered triple of mutually perpendicular rays. A colouring marks exactly one ray in each **required** basis, with no perpendicular pair both marked. Throughout the proof, counts of bases refer only to required bases unless specified. The proof below uses exact integer bounds on three small areas. It requires neither an earlier lower bound on the number of rays nor a catalogue of forbidden graphs.

The [December notes](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/writeup/bases.md) already report eleven bases by a different, partly numerical search. They supply the offer rule and the two cutoffs used below. Their [frame argument](https://github.com/bwesterb/ks/blob/94fe44e2ff626cc9d9aad1231629376b4892a0a3/robot-research/notebook/23-sharper-rules.md) supplies the four untouched bases. The key here is to combine a bound on the number of extra pairs, an overlap correction, and a fourth-moment inequality for the relative positions of the bases.

## 1. How many extra pairs could ten bases have?

Assume there is an uncolourable instance with at most ten required bases. Rays outside their union can be left unmarked, so it suffices to use a finite set. Pass to an inclusion-minimal uncolourable subset, inheriting just those requirements whose three rays remain. Let $T\le10$ count its required bases, $n$ its rays and $e$ its **extra pairs**, the perpendicular pairs in no required basis. Every ray lies in a basis since otherwise it could be added back unmarked. Write

```math
 k_v=\#\{\text{bases through }v\},\quad d_v=\#\{\text{extra pairs at }v\},\qquad
 r=\sum_v(k_v-1)=3T-n .
```

Two different rays have at most one common perpendicular ray. Consequently the orthogonality graph has no four-cycle and no edge belongs to two bases. The degree of $v$ is $2k_v+d_v$.

**Four untouched bases.** Choose perpendicular coordinate axes that do not together form a required basis. For each of the four pairs of opposite closed octants mark all their rays except the axes. This is an independent set. Two non-axis rays in the same closed octant have at least one common nonzero coordinate, so their dot product with consistently chosen signs is positive. Each required basis touching any coordinate plane is hit by every choice. If it contains an axis, the other two rays divide the four choices between them. Otherwise a ray in a plane belongs to two choices, and its two partners have full support and account for the other two. Every basis off all three planes is hit by exactly three choices. Each of the four choices must fail, so at least four bases avoid all three planes.

Let $N(v)$ be the set of rays perpendicular to $v$. Set

```math
 c_v=\sum_{w\in N(v)}(k_w-1).
```

Exactly $k_v+d_v+c_v$ bases touch $N(v)$. Indeed, adding up the basis counts of the neighbours counts twice just the bases through $v$. Taking one axis to be $v$ and the others generic gives $k_v+d_v+c_v\le6$.

Write $s_v=d_v+c_v$. For an extra pair $uv$ with no common perpendicular ray in the set, use both as axes. A required basis touching both neighbourhoods must contain $u$ or $v$, since otherwise there is a common neighbour or a four-cycle. Thus the lists of touched bases overlap in exactly $k_u+k_v$ places, so

```math
 s_u+s_v\le 6 .
```


**Optional triples need a separate count.** An extra pair with a common perpendicular belongs to a unique optional triple $F=\{u,v,w\}$. Its other two pairs are also extra. Take this triple as the frame, permissible precisely because it is optional. A required basis touching any two of the three neighbourhoods must contain an axis. Indeed, either it contains the common perpendicular or two distinct contacts would give a four-cycle unless it contains an axis. Conversely every required basis through one axis touches all three neighbourhoods. There are $K=k_u+k_v+k_w$ of these. Counting the union of all three lists gives

```math
 \sum_{v\in F}(k_v+s_v)-2K\le 6,
 \qquad
 \sum_{ij\subset F}(s_i+s_j)\le 12+2K
 =18+2\sum_{v\in F}(k_v-1).
```

Summing by entire optional triples instead of pair by pair is important. Their edge sets are disjoint, and at most $d_v/2$ of them contain $v$. Hence

```math
 \sum_v d_v(d_v+c_v)=\sum_{ij\text{ extra}}(s_i+s_j)
 \le 6e+\sum_v d_v(k_v-1).
```

Use $\sum d_v=2e$ and $\sum c_v=\sum(k_v-1)(2k_v+d_v)$. After completing the square this says

```math
 6e\le9n-\sum_v\big[(d_v-3)^2+(d_v-2)c_v+(k_v-1)(4k_v+d_v)\big].
```

Each bracket is at least $9(k_v-1)$. For $d=0$ we have $k\ge2$, since a ray with just its two partners could be coloured last. Thus $c\le4$ by the one-axis bound, and the first two terms contribute at least 1. For $d=1$, again $c\le4$, so those terms contribute at least 0. For $d\ge2$ they are nonnegative directly. Whenever $k\ge2$, the factor $4k+d$ is at least 9 except when $k=2,d=0$, where the additional 1 supplies the difference. Substituting $n=3T-r$ now yields

```math
 \boxed{e\le\tfrac92 T-3r.} \tag{1}
```


## 2. Random offers and the cost of missing a basis

Choose a uniform unit vector $u$. Use unit representatives and score a ray $v$ by $(u\cdot v)^2$. In each basis offer its highest-scoring ray if the largest score exceeds $a=483/1000$ or the smallest score is below $b=128/1000$. Otherwise make no offer. Ties and exact threshold equalities have probability zero.

An omission at basis $A$ is the event $Z_A$ that all three scores lie between $b$ and $a$. Write $Z=\Pr(Z_A)$ and $J_{AB}=\Pr(Z_A\cap Z_B)$. If a point has $m$ omissions, then

```math
 {\bf1}_{m>0}\le m-\tfrac15\binom m2\quad(0\le m\le10).
```

The chance of any omission is at most $TZ-\tfrac15\sum_{A<B}J_{AB}$.

For each ray compare the offers in its bases along any spanning tree on those bases. This takes $r$ comparisons. In the absence of omissions a disagreement about the ray requires one basis to offer it and the ray to lose to a higher score in the other. Let $\sigma$ bound this probability for a specified order of the two bases. The total cost is at most $2r\sigma$.

For each extra pair select one basis at either end. These two bases are disjoint. If they shared a ray it would be the unique common perpendicular of the extra pair. The basis at either endpoint would then already contain both endpoints, contrary to the pair being extra. Different extra pairs select different pairs of bases. Two disjoint bases admit at most one perpendicular pair between them, by the common-perpendicular and four-cycle facts. Write $D$ for the resulting set of $e$ pairs of bases and $Q_{AB}$ for the probability they both offer their designated endpoints.

If there is no failure of any of these kinds, marking the offers is a colouring. Therefore

```math
 1\le TZ+2r\sigma+\sum_{AB\in D} Q_{AB}-\tfrac15\sum_{A<B}J_{AB}. \tag{2}
```


## 3. Orientations cannot all be the worst ones

Put

```math
 H_{AB}=\sum_{v\in A,w\in B}(v\cdot w)^4-9/5 .
```

Then $H_{AB}\le6/5$ since the fourth powers are at most the squares. Also

```math
 \sum_{A<B}H_{AB}\ge-3T/5 .
```

Indeed let $X_A=\sum_{v\in A}v^{\otimes4}$, a tensor with entries the sums of products of four coordinates. Its inner product with $X_B$ is the displayed fourth-power sum. Subtract from each $X_A$ its uniform rotation average $M$. For a fixed unit vector the mean fourth power of a coordinate under rotation is $1/5$, so $\langle X_A,M\rangle=\langle M,M\rangle=9/5$. Now $H$ is a Gram matrix with diagonal $6/5$. Expand the squared length of $\sum_A(X_A-M)$.

The [area check](AREAS.md) proves the following rational bounds. All terminating decimals are exact.

```math
 Z\le0.07764,\qquad \sigma\le0.0055,\qquad
 Q_{AB}-J_{AB}/5+0.00092H_{AB}\le0.00484\quad(AB\in D).
```

For other pairs use $-J_{AB}/5+0.00092H_{AB}\le0.001104$. Insert these inequalities in (2), then apply (1) and $\binom T2\le4.5T$:

```math
 \begin{aligned}
 1 &\le 0.07764T+0.011r+0.00484e
   +0.001104\left(\tbinom T2-e\right)+0.000552T\\
 &\le 0.099972T-0.000208r\le0.99972 .
 \end{aligned}
```

This is impossible. Eleven bases are necessary.

The ten-base limit enters both the count in (1) and the overlap correction in (2). The theorem by itself does not rule out small sets with eleven or more bases.
