# The exact angle for four forced steps

Mark two distinct rays. Every ray perpendicular to a mark is unmarked. If two members of a basis are unmarked, its third member must be marked. Count this last inference as one step, even when it immediately exposes a contradiction. No new choices are allowed.

**Theorem.** Suppose the two marks force a contradiction in at most four steps. Their acute or right angle is at least

```math
                    \arccos\sqrt{T_0}=56.0909851202\ldots^\circ ,
```

where $T_0$ is the unique zero in $(0.31122,0.31123)$ of

```math
           18225T^3-28674T^2+10449T-1024 .
```

**Fourteen rays attain the bound.** Each of the two starting rays can be marked on its own, but the pair cannot be marked together.

The [December 29 estimates](https://github.com/bwesterb/ks/blob/9cad3ba7dc48b6aec63e068b31a2dbe49c45b851/robot-research/notebook/27-loose-bases-and-angles.md#4-the-angle-of-a-leaf) gave a strict bound of $56^\circ$ by numerical enclosures. Here a finite rational calculation removes all but one arrangement of the inferences. Two projections in a plane reduce that remaining case to a cubic and an inequality with a double root.

## 1. What a short contradiction looks like

Orient unit representatives $A,B$ so $a=A\cdot B\ge0$. It suffices to consider $a\ge0.557$. A **child** of marks $p,q$ is a unit vector $r$ with

```math
 (r\cdot p)(r\cdot q)=p\cdot q.
```

Every forced mark is such a child of the two marks blocking its partners. Allow hypothetical children throughout the upper-bound argument. For acute parents choose the sign making both dots positive.

As in [the cap argument](ANGLES.md#1-relaxing-the-geometry), the last two marks can be assumed to be perpendicular children, each from a pair of *earlier* marks. The reason is that a child of $p,q$ can be perpendicular to $s$ exactly when the three pairwise dots $a_1,a_2,a_3$ satisfy

```math
 a_1^2+a_2^2+a_3^2+2a_1a_2a_3\le1.
```

This lets us exchange which of the three is the target. The penultimate mark of a shortest contradiction must participate or it could be dropped. A repeated mark can be dropped as well. Shorter chains can be padded before starting with copies of one seed, which is itself an allowed child of the two seeds. The two parent indices for each of the last two children can be chosen distinct.

Write $C,D$ for the first two children. After relabelling, $C$ comes from $AB$. There are two cases.

* In the parallel case $D$ also comes from $AB$. Sort $C,D$ by increasing dot product with $A$.
* In the chain case $D$ comes from $AC$. We may exchange the seeds to arrange this. Now $A\cdot D\ge A\cdot C$ automatically.

The following reduction has a useful asymmetry. We can delay $D$ in the parallel case. Suppose the two final parent pairs are $AC,BD$. Make the child $E$ of $AC$ first. The symmetric criterion on $B,D,E$ permits a child of $BE$ perpendicular to $D$. The four steps now start with $C,E$ in the chain case, and finish with children of $AB,BE$. For the pairs $AC,CD$ the same manoeuvre gives $AB,CE$. Interchanging $C,D$ or the seeds before this operation covers six parallel pairings, namely

```math
 (AC,BD),\ (AD,BC),\ (AC,CD),\ (AD,CD),\ (BC,CD),\ (BD,CD).
```


## 2. The finite test

Use the two-variable bounds of [Section 3](ANGLES.md#3-bounds-for-the-four-step-problem) with the lower bound $557/1000$ in place of $5773/10000$. They apply to both cases for

```math
 0.557\le A\cdot C\le A\cdot D\le1 .
```

For precision, divide this interval into 80 equal closed pieces. In a cell $[x,u]\times[y,v]$ in the upper triangle, use the following lower bounds, with $l=557/1000$.

```math
\begin{array}{c|ccc}
 &B\cdot C&B\cdot D&C\cdot D\\\hline
 \text{parallel}&l/u&l/v&
 \max\{f(x,y), f(l/u,l/v), f(m(x,u),m(y,v))\}\\
 \text{chain}&l/u&
 l(2/v-v)-\sqrt{(1-l^2)(1-y^2)}&x/v
\end{array}
```

Here $f(s,t)=st-\sqrt{(1-s^2)(1-t^2)}$ and $m(x,u)$ is the minimum of $(s+l/s)/\sqrt{2+2l}$ on $[x,u]$. Evaluate at the point nearest $\sqrt l$.

All dots exceed $1/3$, excluding two equal parent pairs. For two distinct pairs take the sum $W$ of the four cross dots, counting a repeated ray as dot one. If their within-pair dot bounds are $h,k$, the [cap estimate](ANGLES.md#2-separating-the-last-two-caps) requires

```math
 W\le
 \begin{cases}
 \sqrt8& h+k\le1,\\
 \sqrt8\big(\sqrt{h(1-k)}+\sqrt{k(1-h)}\big)&h+k>1 .
 \end{cases}
```

The [80-piece calculation](tools/four.py) excludes 35 pairings in each of 3,240 cells, counting equal pairs. The six delayed pairings above and one chain pairing make the full $2\times21$. An [independent check](src/fourgrid.cpp) uses 121 intervals and both orders of distinct pairs. Its comparison for the second line checks $Z=W^2-8h(1-k)-8k(1-h)>0$ and $Z^2>256hk(1-h)(1-k)$, with outward rounding of the input dots.

**The only case left** has $C$ from $AB$, $D$ from $AC$, and the last two perpendicular children from $AB,BD$.

## 3. Two projections and one inequality

Put $u=A\cdot B=a,\ v=B\cdot D,\ w=A\cdot D$. The final parents share $B$, so the [three-angle projection inequality](SPLIT.md#1-two-projections-from-the-same-pole) says

```math
                    (uv+w/3)^3\le uv(1-u^2)(1-v^2).             \tag{1}
```

Make $A$ vertical, scale $B,C,D$ to vertical height one and call their horizontal parts $b,c,d$. The child equations say $b\cdot c=|c|^2,\ c\cdot d=|d|^2$. Thus $c$ lies on the circle with diameter $0,b$, so $2|d|^2\le b\cdot d+|b||d|$.

Set $T=a^2,\ Y=T/(1-T),\ x=|d|/|b|$. Then $0\le x\le1$, $|b|^2=1/Y$, and

```math
 w^2=\frac Y{Y+x^2},\qquad
 uv\ \ge\ w\{T+(1-T)x(2x-1)\}.
```

The lower bound for $v$ is exactly $a(2/w-w)-\sqrt{(1-a^2)(1-w^2)}$. It exceeds $1/3$ by Section 2 or the bound $a-(1-a^2)/(6a)$, obtained by replacing $2/w-w$ by $1+3(1-w)$ and $1-w^2$ by $2(1-w)$. For the latter replacement, minimize the resulting quadratic in $\sqrt{1-w}$.

If $u=1$ or $v=1$, (1) fails immediately. Otherwise the ratio of left to right in (1) increases with $v$ on this range. Indeed $(s+w/3)^3/s$ increases for $s>w/6$, and here $s=uv>0.557/3$. Substituting the smallest possible value of $v$ therefore gives a necessary condition. Write $h=2x^2-x$. After cancellation this condition becomes

```math
 F(Y,x)=Y(4Y+3h+1)^3-27(Y+h)\{Y(1+x^2-2h)+x^2-h^2\}\le0.    \tag{2}
```


## 4. The double root

Let $X\in(0.4633993,0.4633994)$ be the root of

```math
 16X^3-60X^2+33X-4=0 .
```

The endpoints have opposite signs and the derivative is negative there and throughout the interval. Direct substitution gives

```math
 T_0=(16+124X-16X^2)/225,\qquad Y_0=\frac{T_0}{1-T_0}=
 -\tfrac95X^2+\tfrac{81}{40}X-\tfrac1{10}>\tfrac9{20}.
```

It also gives the cubic in the theorem, with opposite signs and negative derivative on the specified interval.

For $Y\ge9/20$, $F$ is strictly increasing in $Y$ throughout $0\le x\le1$. To verify it, write $M=4Y+3h+1,\ L=1+2x-3x^2$. Then

```math
 F_Y=M^2(16Y+3h+1)-27\{(2Y+h)L+x^2-h^2\}.
```

It is enough to check at $Y=9/20$, since $F_{YY}=8M(16Y+3h+1)+16M^2-54L>0$ using $h\ge-1/8,\ L\le4/3$. At that value of $Y$, on $0\le x\le1/2$, the first term exceeds 46 and the subtracted term is below 40. On $1/2\le x\le3/4$ the first exceeds 64 and the second is below 59, using $0\le h\le3/8,\ L\le5/4$. On the remaining interval the first exceeds 140 and the second is below 70, using $h\ge3/8,\ L\le13/16$.

Now divide $F(Y_0,x)$ by $x-X$ twice, reducing coefficients using the cubic for $X$. Both remainders vanish. The quartic quotient is bounded below, coefficient by coefficient, by

```math
 (313x^2-180x+30)x^2+(176x^2-54x+20)>0 .
```

Both quadratics have negative discriminant. Thus (2) is impossible for $T>T_0$, and at equality it requires $x=X$. The [first calculation](tools/four.py) verifies the divisions by interpolation, while [the second](tools/fourcheck.py) expands in powers of $x$, reduces in $T_0$, and separately checks monotonicity by positive Bernstein coefficients.

## 5. The extremal rays

For compact coordinates put $K=1/Y_0$. In the following triples, multiply the first coordinate by $\sqrt K$ and the second by $\sqrt{KX(1-X)}$ to obtain ordinary Euclidean coordinates. Thus the dot product in the displayed coordinates has weights $K,KX(1-X),1$. Take

```math
 A=(0,0,1),\quad B=(1,0,1),\quad C=(X,1,1),\quad D=(X(2X-1),2X,1).
```

The first two projections turn the same angle in the same sense. Define

```math
 P=(1+K)A-B,\qquad Q=\frac{1+K}{B\cdot D}D-B.
```

The last two children are

```math
 S=B+\frac{2XP-KX^2Q}{4X-1},\qquad
 V=B+\frac{2XQ-P/(KX)}{4X-1}.
```

For each of $(A,B,C),(A,C,D),(A,B,S),(B,D,V)$, include the child $z$ and two ordinary Euclidean cross products $p\times z,q\times z$ with its parents $p,q$. These are calculated **after** the coordinate scaling. The child equation gives a basis. Two parent marks force $z$. Finally $S\perp V$.

Together with the seeds these give [14 distinct rays](cert/four.json), 21 perpendicular pairs and four bases. The file lists triples of rational coefficients in $1,X,X^2$ for each unscaled coordinate and for each dot-product weight. In the file the seed indices are 0 and 1, and the children are 2, 5, 8 and 11. Both exact computations verify the four steps. The [independent check](CHECKS.md#check-fourcheck) also tests all $2^{14}$ assignments. Exactly the seed pairs $00,01,10$ can occur.

This is a sharp statement about inference depth. It does not exclude longer derivations or further choices of a mark.

~~~sh
python3 -B tools/four.py
python3 -B tools/fourcheck.py
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined src/fourgrid.cpp -o scratch/fourgrid
scratch/fourgrid
~~~
