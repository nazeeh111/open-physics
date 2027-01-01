# How far two marked rays can force a contradiction

A colouring may be sought by cases. Mark a first ray $P$, then a second $Q$. Every perpendicular neighbour of a mark is now zero. In a basis with two zeros the remaining ray must be marked. Call this last inference a **forced step**. If all three members are already zero, count the step marking the last of the three, which exposes the conflict. The claims below concern chains with no new choices after the two seeds.

**Theorem.** For unit representatives write $a=|P\cdot Q|$. If a contradiction can be reached in at most four forced steps, then $a<0.5773$. If at most five suffice, then $a<0.7$.

These preliminary rational bounds sharpened the [first version of the 29 December notebook](https://github.com/bwesterb/ks/blob/82ec0452d0e248f94567892b5dc9cfcf9e772ada/robot-research/notebook/27-loose-bases-and-angles.md#4-the-angle-of-a-leaf). Its [subsequent version](https://github.com/bwesterb/ks/blob/9cad3ba7dc48b6aec63e068b31a2dbe49c45b851/robot-research/notebook/27-loose-bases-and-angles.md#4-the-angle-of-a-leaf) gives stronger numerical enclosures of $56.0^\circ$ and $49.4^\circ$. The [sharp four-step theorem](FOUR.md) here gives the exact extremum of $56.0909851202\ldots^\circ$. The propagation identity and the symmetric test for the last step come from the notebook. The argument here replaces the final two steps by a test on two spherical caps.

**A consequence for a case tree.** Fix one mark $P$ and branch on a basis $B$. At least one of its members $Q$ has $a^2\ge1/3$, since the three squared dot products sum to one. That branch needs at least five forced steps or a further choice. If one member is already zero by perpendicularity to $P$, then one of the two other members has $a^2\ge1/2$. That branch needs at least six forced steps or a further choice. Both improvements matter here because $0.5773^2<1/3$ and $0.7^2<1/2$.

## 1. Relaxing the geometry

Suppose $p,q$ block two members of an orthonormal basis and $r$ is its third member. Resolving the dot product $p\cdot q$ in this basis gives

```math
 (p\cdot r)(q\cdot r)=p\cdot q. \tag{1}
```

Allow **any** unit vector satisfying (1) as the new mark, even when the required auxiliary rays do not exist in the given set. If $p=q$, this repeats $p$ and adds nothing.

For acute unit parents with dot product $A>0$, orient the child to have positive dot product with both. Their product is $A$, so their sum is at least $2\sqrt A$. All allowed children lie in the cap about the normalized midpoint $m=(p+q)/\sqrt{2+2A}$ with angular radius

```math
 R(A)=\arccos\sqrt{\frac{2A}{1+A}}.
```


We next explain why the last two children may be taken independently. Given $x,y,z$, can a child of $x,y$ be perpendicular to $z$? On the unit circle perpendicular to $z$, the range of the product $(w\cdot x)(w\cdot y)$ has centre $(x\cdot y-(x\cdot z)(y\cdot z))/2$ and half-width $\sqrt{(1-(x\cdot z)^2)(1-(y\cdot z)^2)}/2$. This follows by multiplying the two cosines after projection. Thus for the three pairwise dots $a,b,c$ the answer is yes exactly when

```math
 a^2+b^2+c^2+2abc\le1.
```

This condition is symmetric. If a shortest contradiction uses a penultimate mark among these three rays, treat it as the ray to be perpendicular to. The other two can supply the final child. A shortest contradiction must use the penultimate mark, since otherwise that step could be dropped. With just the seeds, one step cannot yield a contradiction, as each parental dot with its child is nonzero.

Consequently to exclude contradictions of length $k$ we can generate the first $k-2$ marks, then ask whether **any two pairs among the available marks** have children that could be perpendicular. Shorter sequences can be padded at the start by repeating a seed via (1). There is no padding restriction in this relaxed calculation.

## 2. Separating the last two caps

For the two parent pairs $(i,j),(h,l)$, let $A,B$ be their respective dots and let

```math
 W=i\cdot h+i\cdot l+j\cdot h+j\cdot l.
```

Letters for rays in this formula denote oriented unit vectors. The checks keep every dot strictly positive up to these two final steps. If both parent pairs are the same, $A>1/3$ suffices, since $2R(A)<90^\circ$.

For distinct parent pairs a necessary condition for perpendicular children, when the two radii sum to at most $90^\circ$, is

```math
 W\ \le\ 2\sqrt{2}\big(\sqrt{A(1-B)}+\sqrt{B(1-A)}\big). \tag{2}
```

Indeed the distance of the two midpoints plus the two radii must reach $90^\circ$. Compare the midpoint dot product to the sine of the sum of the radii and cancel denominators.

Suppose the only information is $A\ge a,\ B\ge b$.
When $a+b\ge1$, the radii sum to less than $90^\circ$, and the right side of (2) is largest at $a,b$. To see this, write $A=\cos^2 u,\ B=\cos^2 v$ with $u,v\in[0,90^\circ]$. The sum in parentheses is $\sin(u+v)$, with $u+v\le90^\circ$. When $a+b<1$ use $W\le2\sqrt2$ as a necessary condition. This also covers radii with sum above $90^\circ$, since then $4AB<(1-A)(1-B)$ and $W\le 2\sqrt{(1+A)(1+B)}<2\sqrt2$.

It remains to produce rigorous lower bounds on the dots of the four or five available marks.

## 3. Bounds for the four-step problem

Write $A,B$ for the original two unit vectors, $C,D$ for the next two and $a=5773/10000$ for the lower bound on $A\cdot B$. Up to interchanging names, $C$ comes from $A,B$ and $D$ comes either from $A,B$ or from $A,C$. In the first case order $C,D$ by their dot products with $A$. In the second the order is automatic by (1). Set

```math
 a\le x=A\cdot C\le y=A\cdot D\le1.
```

In either case $B\cdot C\ge a/x$.

When both use the seed pair, $B\cdot D\ge a/y$. The dots of the children with the normalized midpoint of $A,B$ are at least $m(x),m(y)$ where

```math
 m(x)=\frac{x+a/x}{\sqrt{2+2a}}.
```

The expression is increasing in the seed correlation in place of $a$, and its minimum over $x$ occurs at $x=\sqrt a$, or at the nearer endpoint if that is outside the interval. If two rays have lower dot bounds $u,v\ge0$ to a common axis, their mutual dot is at least

```math
 C(u,v)=uv-\sqrt{(1-u^2)(1-v^2)}.
```

Apply this to the midpoint and to each seed separately.

When $D$ comes from $A,C$, then $C\cdot D=x/y$. The other dot satisfies

```math
 B\cdot D\ \ge\ a(2/y-y)-\sqrt{(1-a^2)(1-y^2)}. \tag{3}
```

For a proof take $A$ vertical and scale each ray to height one. Denote the horizontal components of $B,C,D$ in this chart by $b,c,d$. Equation (1) says $b\cdot c=|c|^2,\ c\cdot d=|d|^2$. Thus $c$ is a projection of $b$ and $d$ a projection of $c$. Since $c$ lies on the circle of diameter $0,b$, and $d$ on that of diameter $0,c$, we have

```math
 2|d|^2=2c\cdot d\le b\cdot d+|b||d|.
```

Multiply $1+b\cdot d$ by the two original vertical components to recover the unit dot. Using $|d|^2=1/y^2-1$ gives (3).

## 4. Bounds for the five-step problem

The calculation now takes three successive steps with every possible pair of parents at each stage. It tracks lower bounds on all dots, starting at $7/10$. If $p\cdot q=A\ge a$, parametrize the two positive child dots by

```math
 s=1-u(1-A),\quad A/s,\qquad 0\le u\le1.
```

On a subinterval $[u_0,u_1]$ these are bounded below by $1-u_1(1-a)$ and $a/(1-u_0(1-a))$. The common-axis bound $C$ gives a first estimate on the dot with every other earlier mark $w$.

A second estimate is important. Suppose $w\cdot p+w\cdot q\ge L$. The midpoint cap gives a lower bound

```math
 \frac{L\sqrt A-\sqrt{(1-A)(1+A-L^2/2)}}{1+A}.
```

For a bound using only $a,L$ substitute $A=a$ if $L^2(2-a)\le4$. Otherwise use $\sqrt{L^2/2-1}$. To check this minimum put $z=\sqrt{(1-A)/(1+A)}$. We are maximizing

```math
 \arcsin z+\arccos\!\left(\tfrac L2\sqrt{1+z^2}\right)
 \quad\text{for}\quad 0\le z\le\min\big(\sqrt{(1-a)/(1+a)},\sqrt{4/L^2-1}\big).
```

The second endpoint enforces the domain of the arccosine. In the first branch, $L^2(2-a)\le4$ implies $L^2\le2(1+a)$. In the second, $L^2\ge2$ implies that the stationary point $z^2=(4-L^2)/(3L^2-4)$ lies within the arccosine domain. The derivative changes from positive to negative only at $L^2(1+3z^2)=4(1+z^2)$. If the stationary point occurs before the upper limit, taking the cosine there gives the second expression. Endpoint coincidences follow by continuity.

## 5. Exact checks

[Python](tools/angles.py) uses integer square roots and scale $10^{10}$. The [second calculation](src/leaf.cpp) uses a different scale and subdivisions, comparing the final bounds by squaring. Every run tests both the positivity assumptions and the final strict inequality. In the five-step argument there are $1\cdot3\cdot6=18$ histories of pairs before the last two steps. Repeated rays only enlarge the possibilities. See [the first log](CHECKS.md#check-angles) and [the second log](CHECKS.md#check-leafcheck).

~~~sh
python3 -B tools/angles.py
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all src/leaf.cpp -o scratch/leafcheck
scratch/leafcheck
~~~
