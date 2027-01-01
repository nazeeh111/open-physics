# A quantitative test in every orthonormal frame

For every perpendicular pair of full rays, meaning rays with three nonzero coordinates, look at the two terms of the dot product with the same sign. Divide the larger magnitude by the smaller to obtain $R\ge1$. This is independent of rescaling either ray. Ignore pairs involving a zero coordinate.

**Theorem.** Every real Kochen–Specker set on at most 30 rays would have, in **every** orthonormal frame, a pair with

```math
 R\ge 2^{4/71}\approx1.0398.
```

In particular 31 is optimal if, in some frame, all the ratios are below this threshold. At size 31, if all ratios are below $2^{4/73}$ in one frame then the set is congruent to Conway–Kochen.

The proof turns approximate logarithmic equations into exact ones. A useful point is that some of the equations have much smaller errors than the individual coordinates.

## Logarithmic coordinates

Suppose a set violates the asserted conclusion. Delete rays until the uncolourable set is minimal and keep the given frame. Every remaining ray belongs to a basis. Let $n\le N$, with $N=30$ or $31$, and let $\epsilon=\max\log_2 R$, or zero for an empty list. Thus $\epsilon<4/(2N+11)<1/10$.

Use base-two logarithms of the nonzero coordinate magnitudes. For a full pair, subtract the mean of the two like-sign product logarithms from the three product logarithms. The result has entries

```math
 d,\quad -d,\quad 1+\eta,\qquad
 |d|\le\epsilon/2,\qquad
 0\le\eta=\log_2\cosh(d\log 2)\le\epsilon^2/8.
```

The last bound follows by integrating $\tanh x\le x$ for $x\ge0$. Here $\log$ without subscript is natural. A difference between the odd-sign position and either other position lies in the interval

```math
 [\log_2(1+2^{-\epsilon}),\ \log_2(1+2^\epsilon)].
```

This interval contains 1 and has length $\epsilon$. Therefore differences in product logarithms are within $\epsilon$ of those in the desired row $(0,0,1)$, with 1 at the odd-sign position.

We now assign a simpler row to each ray. A row can be shifted by a constant without affecting any difference.

### Full ray in an all-full basis

Use this case whenever possible. Write the basis as $u,v,w$. The odd positions of the three pairs are distinct, because multiplying two sign patterns with identical odd positions would make the third dot product have terms of just one sign. Let $i,j,k$ be the odd positions on $vw,uv,uw$, respectively. Designate $i$ as exceptional for $u$.

The logarithms on $u$ in positions $j,k$ differ by at most $\epsilon$. Twice the difference is the sum of the corresponding product differences for $uv$ and $uw$, minus that for $vw$. The first two sum to the difference of two members of the interval above, and the last is at most $\epsilon$ in absolute value.

Subtract the mean of the logs in $j,k$ from the row and let $t_u$ be the log in position $i$. Then

```math
 |t_u+1|\le3\epsilon/4+\epsilon^2/8\le\epsilon .
```

Indeed apply the functional $L_i-(L_j+L_k)/2$ to the three product rows. For $uv$ and $uw$ it gives $-(1+\eta)/2$ plus a term of magnitude at most $3\epsilon/4$ each. For $vw$ it gives $1+\eta$. Add the first two, subtract the third and divide by two.

Use the fixed row with $-1$ at $i$ and zeros elsewhere. Its errors at the exceptional and the two ordinary slots are at most $\epsilon$ and $\epsilon/2$ respectively. Call these full rays **fixed**.

### Other full rays

Their chosen basis has just one plane ray. The two full members project proportionally onto that plane. Consequently the log difference on the two ordinary slots of either full member is at most $\epsilon/2$, since twice that difference is the log ratio of the two summands of the full pair. Take the exceptional position to be the plane ray's zero. Subtract the mean on the ordinary slots. Keep a variable $t_u$ at the exceptional slot, and zeros at the other two. The true exceptional value is the approximate solution for $t_u$, so the only errors are at the two ordinary slots and are at most $\epsilon/4$ each.

### Plane rays and axes

Here a plane ray has exactly two nonzero coordinates. If it occurs in a basis with two full rays, its two logs differ by at most $\epsilon/2$, by perpendicularity to the proportional projections above. Give both slots label zero. In all other plane rays subtract one of the logs and use a variable for the exact difference. An axis needs only one zero label at its nonzero slot. Actual zero coordinates never receive a logarithm or a label.

## Equations and their errors

For a perpendicular pair, require that the sum of the two rows, on their common support, has the prescribed differences. For two nonzero products the required difference is zero. For three it comes from $(0,0,1)$ in the correct order. Each equation has an integer right side and at most two variables with coefficients $+1$ or $-1$. The residual is the error in the equation when using the approximate values just constructed.

* For two plane rays the two-variable residual is zero. With only one variable the residual is at most $\epsilon/2$.
* For one full and one plane ray, a two-variable equation compares the exceptional slot to an ordinary slot, so its residual is at most $\epsilon/4$. With one variable it is at most $3\epsilon/2$, even if the full ray is fixed.
* For two full rays with distinct exceptional positions $i,j$, compare each to the remaining position $k$. Each comparison gives at most one variable. For the comparison $i,k$ with a variable at $i$, the product difference costs at most $\epsilon$, the first ray at most $\epsilon/4$, and the second ray at most $\epsilon$, or only $\epsilon/2$ if it is variable. Thus a one-variable residual is at most $9\epsilon/4$, or $7\epsilon/4$ if there are no fixed full rays.
* For two full rays with the same exceptional position, the product difference between the two ordinary positions has simplified value zero. It cannot have target $1$ or $-1$, as the residual in that comparison is at most $3\epsilon<1$. Thus the odd-sign position is the exceptional one. Comparing it to the mean of the other two gives the equation $t_u+t_v=1$, substituting $-1$ for fixed rays. The two-variable residual is at most $\epsilon^2/8$ since the ordinary means were subtracted exactly. With one fixed ray it is at most $\epsilon+\epsilon^2/8$.

A comparison involving no variable holds exactly since its residual is an integer of absolute value at most $4\epsilon<1$. Empty supports impose nothing. A one-slot intersection cannot occur on an orthogonal pair.

## Why accumulated error cannot change an integer

If there are $W$ variables, draw $2W+1$ nodes for the two signs of each variable and zero. Write every equation as a difference $z_P-z_Q=b$, and include its reflection $z_{-Q}-z_{-P}=b$. Either edge may be traversed backwards by negating $b$. The approximate potentials telescope on any cycle.

A simple cycle avoiding zero has residual sum in absolute value at most $2W\epsilon/4$. A simple cycle through zero has at most $2W-1$ two-variable edges and two one-variable edges. If any full variable is used, there is at least one fixed plane ray. With no fixed full rays, $W\le N-1$, so the bound for the cycle through zero is

```math
 (2N-3)\epsilon/4+2(7\epsilon/4)=(2N+11)\epsilon/4 .
```

With fixed full rays there are at least three of them, so $W\le N-4$. The bound becomes $(2N-9)\epsilon/4+2(9\epsilon/4)=(2N+9)\epsilon/4$. If there is no full variable the two-variable residuals are zero and the two pins contribute at most $3\epsilon$.

All these bounds are below 1. The sum of the integer right sides must therefore vanish on every simple cycle, including two-edge cycles. All closed walks split into such cycles. Summing differences along paths produces exact integer potentials. Replace $z_P$ by $(z_P-z_{-P})/2$ to enforce opposite signs and zero at the zero node. Reflection guarantees all equations still hold.

The resulting half-integers give labels modulo 5, since 2 has a multiplicative inverse there. Preserve signs and supports and subtract the first nonzero slot's label on each ray. We have a graph map to [the five-label graph](FIVE.md). Its [finite exclusion](FIVE.md#the-finite-proof) and [equality classification](EQUALITY.md) prove the theorem. The 31-ray example has ratio 1 in its displayed frame.
