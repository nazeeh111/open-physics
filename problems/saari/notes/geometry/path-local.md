# The path with inactive middle force for arbitrary positive masses

This is an alternative to the two large resultants in [the path calculation](surface-path.md). We use the same reduction up to equations (1)–(3) there. Neither the inactive middle force nor a shrinking pair requires a generic mass hypothesis in the proof below. The active middle force is a separate problem.

## The independent variable

We use the notation of the linked calculation. The leading end factors $A,B_1$ and the center factor $D$ obey
$$
       A''=-x^3 A,\qquad B_1''=-g v^3 B_1,\qquad D''=0,
       \quad v=e-x,\quad e=0\text{ or }1,\quad g>0 .
$$
Here $e=1$ for physical end lengths tending to nonzero constants, called units, and $e=0$ for shrinking ends. Primes refer to the scaled time. The nonconstant ratio $y$ is proportional to $D/A$, and $q=1-y$ to $D/B_1$. Write $\partial=d/dy$ and
$$
 M=y x^3+q g v^3,\qquad H=-yqM/2,\qquad
 \Lambda=2/y-2x^3/(qM),\qquad k=D'/(D y').
$$
The kinematic identities from (3) are
$$
 (y')^2=H,\qquad \partial H/(2H)=\Lambda-2k,\qquad
                        \partial k=k(k-\Lambda).                  \tag{6}
$$
We require another scalar identity only in the critical case of the linked proof. Put
$$
 \begin{split}
 P_A=x^{-2},\qquad &P_B=1/(gv^2),\qquad u_A=x,\quad u_B=v,\\
 J_i&=H\partial^2 P_i+\tfrac12(\partial H)\partial P_i-2u_i .
 \end{split}
$$
These are $P_i''-2u_i$. The two radial equations with an unknown common forcing coefficient $Z$ give
$$
 J_A'=yZ'+(2yD'/D-y')Z,\qquad
 J_B'=qZ'+(2qD'/D+y')Z .
$$
Indeed these are the equations immediately before (5) of the path calculation. Eliminate $Z=y\partial J_B-q\partial J_A$ and add the equations to get
$$
      y(\partial+2k)\partial J_B-q(\partial+2k)\partial J_A=0 .    \tag{7}
$$
This step uses no division by a derivative of $x$ or by $H_x$.

The ratio $k$ is algebraic over $\mathbb C(y)$ in both cases. For $e=1$, so is $x$. Here is the justification. On the divisor the initial reduction of the dimensionless ratio $y$ is a transcendence basis and varies in the leading motion. The quantities $y'$ and $D'/D$ use the same frozen time factor, which cancels in $k$. The latter logarithmic derivative is computed as $w'\cdot u/(w\cdot u)$ at leading order, with $w$ the relative center vector and $u$ the first end vector. Explicitly, lifts in physical relative coordinates before any frozen time rescaling, with time derivation $\delta$, are
$$
        \widehat y=\frac{w\cdot v}{a\,u\cdot v},\qquad
        \widehat k=\frac{(\delta w)\cdot u}{(w\cdot u)\,\delta\widehat y}.
$$
Hence $k$ is the reduction of a ratio of elements of the reduced phase field, of order at least zero. At the generic point the leading derivative of $y$ is nonzero since $y$ varies. More explicitly, if the scaled derivation annihilated the residue of $y$ it would annihilate the entire residue field, and the frozen higher derivatives of this unit would all have zero reduction as well. For $e=1$ the end reciprocal $x$ is likewise the residue of a unit up to a constant factor. Each algebraic relation in these residues holds throughout the leading series by the valuation-preserving derivative rule. Consequently we can work at a place over $y=0$ on their algebraic curve, using Puiseux expansions. In the case $e=0$ no such assertion about $x$ is needed.

## A logarithmic obstruction

If $\Lambda=2/y+l+o(1)$ with $l\ne0$, a nonzero algebraic $k$ is impossible. In fact $j=1/k$ satisfies
$$
                         \partial j=\Lambda j-1.
$$
The lowest exponent on a Puiseux branch must be one, with coefficient one. A lower exponent would have to be two, and a higher one cannot balance the constant term. Writing $j=y+u$ gives $(\partial-2/y)u=ly+o(y)$ with $\operatorname{ord}u>1$. The left side has no term of degree one, a contradiction. This is a residue obstruction to meromorphic continuation on the finite root cover.

## Shrinking ends

Here $v=-x$, $M=R x^3$ for $R=(1+g)y-g$, and $\Lambda=2/y-2/(qR)$. Thus $l=2/g\ne0$ and $k=0$. The second identity in (6) forces
$$
        f=\partial x/x=(2\Lambda-1/y+1/q-(1+g)/R)/3.
$$
Compute
$$
 P=J_A/x=-yqR(2 f^2-\partial f-\Lambda f)-2,\qquad
 J_B/x=P/g+2/g+2 .
$$
With $\mathcal D=\partial+f$, divide (7) by $x$. It now reads
$$
 0=y\mathcal D^2(P/g+2/g+2)-q\mathcal D^2 P
 =-\frac{4(g+1)^2}{81gR^2}
  \left[(g+1)^2 y^2+(-7g^2-2g+5)y+6g^2-75g\right].
$$
The leading coefficient in brackets is positive. A nonconstant $y$ cannot satisfy this identity. The rational simplification is checked [here](check_path_local.py).

## Unit ends

We analyze (6) above $y=0$. Write $\nu y=1$. For any nonzero Puiseux function $a$, $y\,\partial a/a$ tends to $\nu a$. In particular, when $\Lambda=\lambda/y+o(y^{-1})$, the second equation gives $k=\kappa/y+o(y^{-1})$ with
$$
         \kappa=(2\lambda-\nu H)/4 .
$$
The last equation requires $\kappa=0$ or $\kappa=\lambda-1$. If $\lambda=1$ and $\kappa=0$, then $k$ must vanish identically, since otherwise $y\,\partial k/k$ tends to $-1$ but $\nu k>-1$.

If $x$ tends to a finite value different from 1, then $\lambda=2$ and $\nu H=1$, giving the impossible $\kappa=3/4$. If $x$ has a pole, then $\Lambda=2/y+2/g+o(1)$, so $k=0$ by the logarithmic obstruction. But $\nu H=1+3\nu x<1$, incompatible with $k=0$. Thus $v=1-x$ tends to zero. Set $r=\nu v>0$.

* If $3r<1$, then $\lambda=2$, $\nu H=1+3r$, and $1/2<\kappa<3/4$, impossible.
* If $3r>1$, then $\lambda=0$, $\nu H=2$, and $\kappa=-1/2$, impossible.
* If $3r=1$, put $c=\lim g v^3/y\ne0$. If $c=-1$, then $\nu M>1$, so $\Lambda$ has a pole of order greater than one. The second identity gives $k\sim\Lambda/2$, while $\partial k/k=k-\Lambda$ cannot have a pole of order greater than one. Otherwise $\lambda=2c/(1+c)$ and $\nu H=2$. Thus $\kappa=(\lambda-1)/2$, forcing $\lambda=1$, $c=1$ and $k=0$.

In this last case $H\sim-y^2$ and $v\sim a y^{1/3}$ with $ga^3=1$. On a nonconstant leading monomial $y^d$ the operator $H\partial^2+\tfrac12(\partial H)\partial$ has leading multiplier $-d^2$. Hence
$$
 J_A=-2+\tfrac{16}{9}a y^{1/3}+o(y^{1/3}),\qquad
 J_B\sim-\tfrac49 a y^{-2/3}.
$$
The coefficients at $y^{-5/3}$ in $y\partial^2J_B$ and $q\partial^2 J_A$ are $-40a/81$ and $-32a/81$. This contradicts (7) and completes the critical case.

The argument only uses $g>0$ and the local field structure. None of the possible values of $g$ is excluded by a specialization. For the noncritical clocks use the early comparisons in [the path calculation](surface-path.md).
