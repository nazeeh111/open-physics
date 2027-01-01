# A shared ray can lose only once

**Theorem.** Let a finite list of $T$ distinct unordered orthogonal triples of distinct real rays in three dimensions require one mark per triple, with every perpendicular pair forbidden to carry two marks. Count the rays in the union of the listed triples. Call these triples bases. A ray is shared if it occurs in two or more bases. Write

* $E$ for the number of perpendicular pairs outside the listed bases,
* $J$ for the number of pairs **within** a listed basis with both ends shared.

If no colouring exists, then

```math
                    \boxed{53367\,T+13316\,(E+J)\ \ge\ 1000000.}
```

In particular **eleven bases require $E+J\ge32$**, because $53367\cdot11+13316\cdot31=999833$. If every basis has at most one shared ray, $J=0$. This includes four pairs of bases sharing one ray apiece and three isolated bases on 29 rays, or three such pairs and five isolated bases on 30 rays.

These are necessary counts. Even in the first of those cases one has to handle 32 or more extra pairs. The argument proves no exclusion of eleven bases as a whole.

The ordering and transfer of marks come from [Round 35](https://github.com/bwesterb/ks/blob/f1a984b2144cda693091ae25dc45f55416327bf4/robot-research/notebook/35-taking-over.md). The [calculation in Round 37](https://github.com/bwesterb/ks/blob/db234e827acddcbf0e9c353fa818143315da406a/robot-research/notebook/37-squeezing.md) obtains 31 extra pairs for the four pairs of bases and three isolated bases. Here we group the possible failures at a **ray**, across all bases containing it. The numerical improvement hinges on just one arrangement of seven lines in a plane.

## 1. Which event must occur?

Take a uniform direction $p$ on the sphere, and give a unit representative $v$ score $|p\cdot v|$. Ties have measure zero. Visit rays in decreasing order of score. Mark a ray unless it has a marked perpendicular neighbour, with the following exception. A previously marked neighbour that belongs only to a single basis containing the current ray can give up its mark. If all conflicts can be removed this way, remove those marks and make the new one.

This preserves independence and never uncovers a basis already hit. Thus if the procedure fails, some basis has never been hit. Look at its highest-scoring member $v$. That member must have encountered a higher-scoring neighbour that could not give up its mark.

Let $k$ be the number of bases containing $v$. Their partner pairs give $k$ orthogonal pairs of lines $A_1,\ldots,A_k$ in $v^\perp$. Form a set $S$ of neighbours of $v$ as follows.

* Include all neighbours joined to $v$ by an extra pair.
* If $v$ is shared, include its shared basis partners too.

Put $d=|S|$. A private basis partner could give up its mark, and if $v$ occurs just once, neither partner in its only basis can have higher score than $v$ in the failure just described. Consequently, at **some** ray the following event occurs.

> The score of $v$ exceeds both scores in at least one pair $A_i$, and some member of $S$ has higher score than $v$.

Let $D_v$ be the probability of this event. It is a union over the $k$ bases. We have

```math
 \sum_v D_v\ge 1,\qquad \sum_v k_v=3T,\qquad \sum_v d_v=2(E+J).
```

There is no double counting of a pair within different listed bases, since two distinct rays have a unique common perpendicular. It will suffice to prove the following bound for each ray, without restrictions on the rest of the graph.

```math
                  D_v\le a k+b d,\qquad
            a=\frac{17789}{10^6},\quad b=\frac{6658}{10^6}.                 \tag{1}
```


## 2. A circle calculation

Measure distances around the circle of lines in $v^\perp$ modulo $\pi$. For gap lengths use units of a quarter turn, so the whole circle has length 2 and orthogonal partners are a unit apart.

The absolute height $z=|p\cdot v|$ is uniform on $[0,1]$ and independent of the azimuth. A neighbour at angular distance $\theta$ in radians beats $v$ exactly when

```math
                  z<G(\theta)=\frac{\cos\theta}{\sqrt{1+\cos^2\theta}} .
```

At a fixed height below $1/\sqrt2$, let $r$ be the angular radius defined by $z=G(r)$. The azimuth is then covered by an interval of radius $r$ at each neighbour that could beat $v$. No higher height contributes. For an orthogonal pair the complementary proportion is $(1-4r/\pi)_+$. The event at $v$ requires membership in the union of $d$ intervals and in the union of the $k$ complementary sets. Hence

```math
 D_v\le\int_0^{\pi/4}(-G'(r))\,
            \min\{2dr/\pi,\ k(1-4r/\pi),\ 1\}\,dr .                     \tag{2}
```


For a finite nonempty set of lines $X$ on this circle define $L(X)$ to be the probability that some line of $X$ beats $v$. Integrate up to the height $G$ of the nearest line and split each successive gap at its midpoint. This gives

```math
 L(X)=\sum_{\text{gaps }x} F(x),\qquad
 F(x)=\frac2\pi\int_0^{\pi x/4}G(r)\,dr
     =\frac2\pi\arcsin\frac{\sin(\pi x/4)}{\sqrt2}.                     \tag{3}
```

In particular $F(0)=0,\ F(1)=1/3$, and $F$ is concave since $G$ decreases. Use the function

```math
        A(u)=uF(2/u)-2F(1),\qquad u\ge2 .
```

It is concave by taking the second derivative, $4F''(2/u)/u^3$. Dropping the cap of 1 in (2) gives

```math
                         D_v\le k A(2+d/k).                           \tag{4}
```

Indeed the resulting integrand, apart from $-G'$, is $k$ times the difference of $\min(2ur/\pi,1)$ and $\min(4r/\pi,1)$ with $u=2+d/k$. The integral of the first minimum over $0\le r\le\pi/2$ against $-G'$ is $uF(2/u)$ by integration by parts. This also works for nonintegral $u$.

## 3. All cases except two bases and three neighbours

Put $t=d/k$. For $t\le1$, concavity and $A'(3)>b$ imply

```math
                       A(2+t)-bt\le A(3)-b<a .
```

For $t\ge2$ use $A'(4)<b$ and $A(4)-2b<a$ in the same way. This leaves only $1<t<2$.

If $k\ge3$, divide (2) by $k$ and replace the third entry of the minimum by $1/3$, making an upper bound. For $t\ge1$ the resulting integral is

```math
                \frac{2A(3)+A(3t)}3 .
```

To see this, for $r\ge\pi/6$ the second entry wins. On the earlier interval the gain over $t=1$ is one third of the difference of $\min(6tr/\pi,1)$ and $\min(6r/\pi,1)$. Integrate as in (4).

The tangent to $A$ at $37/10$ gives an affine upper bound for the last display. The slope in $t$ is smaller than $b$, and at 1 the tangent bound is below $a+b$. This proves (1) for $k\ge3$. For one basis no integer $d$ remains. For two bases only $d=3$ remains. In this case (4) gives about $0.0562925$, while (1) requires $0.055552$.

## 4. Seven lines and the exceptional case

Write $A,B$ for the two orthogonal pairs of partners and $U=A\cup B$. Use $S$ for the three higher-score competitors. We may separate coincident lines by a limiting argument, since (3) depends continuously on the positions of the lines. Inclusion and exclusion for the two ways $v$ can lead a basis gives

```math
              D_v=L(A\cup S)+L(B\cup S)-L(U\cup S)+L(U)-4F(1).         \tag{5}
```

For example, the probability that $v$ leads the first basis and loses to $S$ is $L(A\cup S)-L(A)$. The intersection of the two events has probability $L(U\cup S)-L(U)$.

The four points of $U$ alternate between $A$ and $B$ on the circle, with successive gaps $g,1-g,g,1-g$. Expand the four $L$ terms in (5) using (3). **All negative gaps cancel.** For a gap of $U\cup S$ with an endpoint in $S$, cancel it with the corresponding gap in $A\cup S$ or $B\cup S$, using either one when both endpoints are in $S$. For a gap with both endpoints in $U$, cancel it with the same gap in $U$. There remain exactly seven positive terms $F(x)$, with lengths summing to 4. The term $-4F(1)$ is carried separately.

Call a gap of $U$ occupied when it contains a point of $S$. There are three possibilities.

1. **Three occupied gaps.** The surviving gaps of $U$ are $g,g,1-g$, naming the repeated length $g$. The four other lengths sum to $3-g$. By concavity,

```math
         D_v\le 2F(g)+F(1-g)+4F((3-g)/4)-4F(1).                       \tag{6}
```


2. **Two opposite occupied gaps.** Both have length $g$. One contains two points of $S$, the other one. In a gap containing points at $0<x_1<\cdots<x_j<g$ measured from its left endpoint, the additional surviving lengths are

```math
              1-g+x_1,\quad x_2-x_1,\ \ldots,\ x_j-x_{j-1},
                      \quad 1-x_j.
```

   Indeed the two shorter end gaps are cancelled, leaving the gaps reaching past each end to the next partner of the other pair. Each list sums to $2-g$. Thus

```math
       D_v\le 2F(g)+3F((2-g)/3)+2F((2-g)/2)-4F(1).                    \tag{7}
```


3. **Two consecutive empty gaps.** This covers the other cases. Their union, from one member of $A$ to the next or one of $B$ to the next, gives a surviving length 1. The other six lengths sum to 3. Hence

```math
                          D_v\le6F(1/2)-3F(1).                        \tag{8}
```


Both (6) and (7) are concave functions of $g\in[0,1]$. For (6) use the tangent at $54267/100000$, and for (7) the tangent at $59826/100000$. The larger endpoint value of each tangent bounds the whole expression. Upper bounds on (6), (7), (8) are respectively $0.055551932,\ 0.053903985,\ 0.046657161$. Each is strictly less than $2a+3b=0.055552$. This completes the exceptional case and proves (1).

## 5. Exact verification and scope

The [arithmetic checker](tools/fan.py) uses $\sin$ and $\arcsin$ with outward integer rounding and explicit series tails. It checks the tangent inequalities at both endpoints, the slopes in Section 3 and the final integer arithmetic. For differentiation it uses

```math
       F'(x)=\frac{\cos(\pi x/4)}{2\sqrt{2-\sin^2(\pi x/4)}} ,
       \qquad A'(u)=F(2/u)-(2/u)F'(2/u).
```

An [independent check](tools/fancheck.py) uses rational cosine bounds and inversion by bisection, and [confirms every tangent bound](CHECKS.md#check-fancheck). The [log](CHECKS.md#check-fan) also includes an integer maximization for zero through seven shared rays, each occurring twice, among eleven bases. The cutoff $d\le 11$ in the table follows because each competitor belongs to some basis avoiding $v$, and each such basis supplies at most one ray in $v^\perp$. The additional bound $D_v\le dA(3)$ for two bases follows by taking one competitor at a time. In (2) fold its interval onto a circle of circumference $\pi/2$. At $r\le\pi/4$ the interval projects injectively apart from endpoints. The two complementary sets are periodic with this period, so the part of the interval they cover has length at most twice $\pi/2-2r$. After division by $\pi$ this gives the integrand of (2) with $d=k=1$. The table is supplementary.

~~~sh
python3 -B tools/fan.py
python3 -B tools/fancheck.py
~~~

The proof permits additional orthogonality and additional bases whose coverage is optional. In such an application $J$ counts only pairs in the specified bases and $E$ counts all other perpendicular pairs in their union. For eleven bases the conclusion is $E\ge32-J$. In particular, one cannot discard $J$ without an extra argument when a basis contains two shared rays.
