# Checking the three area bounds

These calculations support [the eleven-basis argument](TEN.md). The integral bounds are finite rational sums. No floating-point trigonometric evaluation or nonlinear solver is needed. The C++ programs use signed integer arithmetic for the inequalities. Elapsed times in the output are informational.

## One basis and two bases with a common ray

For a fixed ray let $x$ be the absolute value of the component of a uniformly random unit vector along it. This is uniform on $[0,1]$. The other two components, up to signs and order, are $\sqrt{1-x^2}(\cos\theta,\sin\theta)$ with the angle folded into $[0,\pi/4]$. Write $a=0.483, b=0.128$.

For an omission, $x$ must lie between $\sqrt b$ and $\sqrt a$. The smaller of the other two squared components must be at least $L=\max(b,1-a-x^2)$. Thus

```math
 Z=\int_{\sqrt b}^{\sqrt a}\left[1-\frac4\pi\arcsin\sqrt{L/(1-x^2)}\right]_+\,dx .
```

Here the positive part replaces negative values by zero.

For an ordered disagreement only $r=(1-b)/2=0.436\le x^2\le 1/2$ matters. Indeed an offered ray has score at least $r$, and a score above a half always wins. Put

```math
 p=\arcsin\sqrt{(1-2x^2)/(1-x^2)},\qquad
 q=\begin{cases}\arcsin\sqrt{b/(1-x^2)}&x^2<a,\\ \pi/4&x^2\ge a.\end{cases}
```

For the first basis to offer the shared ray, the folded angle must be in $[p,q]$. Keep the sign of this angle before folding, so it is uniform on $[-\pi/4,\pi/4]$. If the other basis is rotated by $\gamma\in[0,\pi/4]$, the shared ray loses in that basis within distance $p$ of $\gamma$ modulo $\pi/2$. The required conditional probability is therefore $2/\pi$ times the sum of the lengths of intersections of $[p,q]$ with

```math
 [\gamma-p,\gamma+p],\qquad [\pi/2-\gamma-p,\pi/2-\gamma+p].
```


[The first program](src/caps.cpp) uses $2^{17}$ equal intervals of $x$ on $[0,1]$ and 1,024 equal rotation intervals. In the omission integral it bounds the numerator below and denominator above. In the mismatch integral it enlarges each interval by bounding endpoints outwards. The functions $p,q$ are decreasing and increasing respectively. Square roots use binary search on the exact fraction. The program brackets $S\sqrt{p/q}$ by consecutive integers using $k^2q\le pS^2<(k+1)^2q$ in 128-bit arithmetic. For $0\le s\le1/2$, it evaluates $\arcsin\sqrt s=2\arctan(\sqrt s/(1+\sqrt{1-s}))$ by alternating sums through degree 29 at an argument below a half. The next term has magnitude less than $2^{-31}/31$. Rounding is outwards in units of $2^{-29}$. The two bounds obtained are

```math
 Z\le\frac{5462326285836}{70368744177664}<0.07764,\qquad
 \sigma\le\frac{369578201083}{70368744177664}<0.0055 .
```


## Two disjoint bases joined by a perpendicular pair

Choose the two designated rays as the first and second axes. Write the absolute components of the random vector as $(1+w,1-w,t)/D$, where $-1\le w\le1, t\ge0$, and $D^2=2+2w^2+t^2$. The area element on this octant is $2D^{-3}\,dw\,dt$, obtained by differentiating the unit vector. The two independent signs are the signs of the products of the first and third components and of the second and third components. For each of the four sign patterns the probability element is

```math
 \frac{dw\,dt}{\pi D^3}.
```


Choose the signs of the first and second axes independently. This lets us reflect each companion pair in its own plane, exchanging its two members as needed, so that both angles $\alpha,\beta$ lie between 0 and $\pi/4$. These reflections only permute the four equally likely sign patterns. For the first basis the components before division by $D$ are

```math
 1+w,\quad (1-w)\cos\alpha+\epsilon t\sin\alpha,\quad
 (1-w)\sin\alpha-\epsilon t\cos\alpha .
```

For the second replace $w$ by $-w$, use $\beta$, and use the other sign. The relative rotation matrix has one zero entry. Its fourth powers sum to

```math
 U(\alpha)+U(\beta)+U(\alpha)U(\beta),\qquad
 U(\theta)=\cos^4\theta+\sin^4\theta .
```

In fact four entries have absolute values $\cos\alpha,\sin\alpha,\cos\beta,\sin\beta$, and the other four nonzero magnitudes are the pairwise products between the first and second pair.

### Upper bound on joint offers

A joint offer implies $(1-|w|)^2\ge rD^2$, so $t<1$. On a strip $l\le t\le u$ we may take

```math
 |w|\le W=\max(0,1-\sqrt{r(2+l^2)}).
```

If the square root exceeds one the strip contributes zero. Set $A=\sqrt{a(2+l^2)}$ and $B=\sqrt{b(2+u^2+2W^2)}$. Suppose one companion component is bounded below by $k(1-w)+s$, with $k\ge0$. Winning requires $1+w\ge k(1-w)+s$, so

```math
 w\ge (k+s-1)/(1+k).
```

In addition either $w\ge A-1$, or some companion has absolute value at most $B$, giving $w\ge(k+s-B)/k$ for that companion when $k>0$. With $k=0$ this alternative is unrestricted when $s\le B$, impossible otherwise. Taking the minimum for the alternatives and maximum for the simultaneous requirements gives one lower bound $w\ge q_1$. The second basis gives $-w\ge q_2$. The joint width is at most $[-q_1-q_2]_+$. Multiply by the strip width and the upper density $1/(\pi(2+l^2)^{3/2})$.

### Lower bound on joint omissions

It is safe to ignore any part of an omission region. Restrict to $t\le1$ and $|w|\le W'$, starting at $W'=0.16$ and three times taking the smaller of the current value and $\max(0,\sqrt{a(2+u^2+2W'^2)}-1)$. Any nonnegative choice here works. Require each component, with its displayed sign, to be between

```math
 L=\sqrt{b(2+u^2+2W'^2)}\quad\text{and}\quad A .
```

These sufficient conditions put all its squared normalized components in $[b,a]$. For each companion enclose the component between $k(1-w)+s$ and $K(1-w)+S_0$. Impose the lower bound on the former and the upper bound on the latter. The constraints are linear in $w$. Intersect the resulting interval for the first basis with the reflection of that for the second basis. Multiply its length by the strip width and the lower density $1/(\pi(2+u^2+2W'^2)^{3/2})$.

### Finite cover of all angle pairs

[The second program](src/contact.cpp) bisects in $p=\tan(\alpha/2)$ and the corresponding parameter for $\beta$. It starts with a square containing $[0,\sqrt2-1]^2$, discards the redundant half by symmetry and skips intervals lying wholly above the upper endpoint. The formulas $\cos\alpha=(1-p^2)/(1+p^2)$ and $\sin\alpha=2p/(1+p^2)$ give rational interval bounds. The function $U$ decreases on the angular range in question. The program uses its upper bound at each left endpoint.

At level $d$ the parameter intervals have width $2^{-d}$. The number of uniform strips on $0\le t\le1$ is $\max(128,2^{d+1})$. Bounds on components use the smallest and largest permissible coefficient of $1-w$ and the corresponding bounds on the signed term containing $t$. All divisions round in the safe direction, on a grid of spacing $2^{-25}$. Products accumulating area retain both factors of the grid scale until after the sum. The computation stops on a rectangle only if

```math
 Q_{AB}-J_{AB}/5+0.00092H_{AB}\le0.00484
```

holds throughout. All remaining rectangles close at level 11. The [log](CHECKS.md#check-contact) records the number entering and leaving each level. A coarse level may have a large upper bound because its unresolved cells go on to the next level.

### Replay

Use a compiler with signed 128-bit integer support. The secondary calculations use floating-point estimates to start their square roots. Integer comparisons correct and check the final rounding.

```sh
mkdir -p scratch
python3 -B tools/pi_check.py
c++ -std=c++17 -O3 src/caps.cpp -o scratch/caps
scratch/caps
c++ -std=c++17 -O3 src/contact.cpp -o scratch/contact
scratch/contact
```

The [short rational calculation](tools/pi_check.py) checks both enclosures of $\pi$ by the alternating series in Machin's identity. The angular calculation and the combinatorial argument are separate. Neither program has a table of candidate graphs as input.

## Two independent calculations

[An independent integrator](tools/second_caps.cpp) changes the order of integration. Write $t=\tan\theta$ for the folded slope in the one-basis calculation, so $0\le t\le1$. The density is $4\,dx\,dt/(\pi(1+t^2))$, split evenly between the two ways of unfolding the angle. At fixed $t$, an omission requires

```math
 \max\{b,1-a(1+t^2)\}\le x^2\le\min\{a,1-b(1+1/t^2)\}.
```

Both bounds are most permissive at the upper end of a slope strip. For an ordered disagreement the first offer requires

```math
 x^2\ge\max\left\{\frac1{2+t^2},\min\{a,1-b(1+1/t^2)\}\right\}.
```

The two terms in the maximum are respectively nonincreasing and nondecreasing. The second frame requires $x^2\le D/(1+D)$, where $D$ is the greater of the squared cosine and squared sine of $\theta-\gamma$ or $\theta+\gamma$, according to the unfolding. For the difference the closest two slopes give the upper bound. For the sum take the larger of the squared cosine at the lower endpoints and the squared sine at the upper endpoints. These are rational functions of $t,\tan\gamma$, including the grid endpoints. The convention at $t=0$ uses the one-sided limit. The program uses $2^{17}$ strips for omissions, $2^{11}$ strips and as many rotation intervals for disagreement. Every square-root estimate is corrected and checked by squaring integers. The [result](CHECKS.md#check-caps_alt) gives $Z\le20836444/2^{28}$ and $\sigma\le1411694/2^{28}$.

[A second contact calculation](tools/second_area.cpp) uses $x$ as the absolute first component and $t$ as the ratio of the absolute third component to the absolute second. Thus the other components in magnitude are $y=\sqrt{1-x^2}/\sqrt{1+t^2}$ and $z=ty$. For each of four sign choices the density is $dx\,dt/(2\pi(1+t^2))$. Joint offers require $x^2,y^2\ge0.436$, which gives $t<1$. For the lower bound on joint omissions it is safe to ignore $t>1$.

This time the angle parameters are $\tan\alpha,\tan\beta$ themselves, both in $[0,1]$. The two companion components of the first basis have the form $m\sqrt{1-x^2}$. In the second basis the form is $kx+h\sqrt{1-x^2}$, with $k\ge0$. Coefficients are bounded on each slope rectangle. For the joint-offer upper estimate the second form is increasing if $h<0$ and concave otherwise. If it exceeds the small-companion cutoff at an intermediate point and at the upper endpoint, it exceeds the cutoff on the interval between them. This justifies the one-sided bisection in `small`.

For the joint-omission lower estimate, restrict the second frame to $0.55\le x\le0.70$, where

```math
 1.274-0.8x\le\sqrt{1-x^2}\le1.281-0.8x .
```

The lower inequality follows from concavity and the two endpoints. The upper one follows from Cauchy–Schwarz since $\sqrt{1+0.8^2}<1.281$. This converts the inner tests into linear inequalities. The two frames can be interchanged for a second bound on the same probability. The [separate cover](CHECKS.md#check-chart2) closes all angle pairs by a subdivision into 1,024 parts per axis. Both contact calculations use the same geometric inequalities and different domains of integration.

~~~sh
c++ -std=c++17 -O3 tools/second_caps.cpp -o scratch/caps-alt
scratch/caps-alt
c++ -std=c++17 -O3 tools/second_area.cpp -o scratch/contact-alt
scratch/contact-alt
~~~
