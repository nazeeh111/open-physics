# Independent certificate for the three-dimensional Gaussian integral

At the fixed relative Gaussian scale $7/20$, the normalized full-area
expression is **strictly greater than 5.091118658300**.

Run from the Kelvin project root with Python 3.10 or later and assertions enabled.

```sh
python3 -B investigations/checkclock/verify.py
```

This calculation gives a lower bound on the numerical expression in
[Novaga and Song, Proposition 4, equation (10)](https://arxiv.org/pdf/2611.34898v2#page=7).
The geometric hypotheses under which this expression controls perimeter
are separate. The paper's proposition concerns parallelohedra. No
unrestricted partition comparison is assumed in this calculation.

## Normalization and truncation

Write $\phi,\Phi$ for the standard normal density and cumulative distribution
function. Use the radius $r_3=(3/(4\pi))^{1/3}$ of a volume-one ball as
unit of length, and take $\sigma=7/20$ in these units. Thus the paper's
variance parameter is $v=3\sigma^2=147/400$.
Let $q(r)$ be the probability that a Gaussian of covariance $\sigma^2 I$
and center $(r,0,0)$ falls in the unit-radius ball. Put
$x_\pm=(1\pm r)/\sigma$. Conditioning on the first coordinate $y$
gives transverse probability $1-\exp(-(1-y^2)/(2\sigma^2))$ for $|y|<1$.
Integration in $y$ yields, for $r>0$,

$$
q(r)=\Phi(x_-)+\Phi(x_+)-1+
\frac{\sigma}{r}\big(\phi(x_+)-\phi(x_-)\big).
$$

The probability itself is regular at zero. All quadrature nodes are
strictly positive. By the two-tail formula for $F$ in §2.2 of the paper,

$$
f(r,t)=r^2q(r)\left[1-\Phi(t)^{1/q(r)}-\Phi(-t)^{1/q(r)}\right],
\qquad I=\int_0^\infty\int_0^\infty f(r,t)\,dt\,dr.
$$

Both powers are bounded by their bases. Thus $f\ge0$ and it suffices to
bound the integral on $[0,R]\times[0,T]$ with $R=7/2$, $T=36/5$.
In equation (10), use $4\pi r_3^3=3$ and $b_3=3/r_3$.
The full-area expression is

$$
\sqrt2\,b_3 D_3(v)=\frac{(36\pi)^{1/3}\sqrt2}{\sigma}\, I.
$$

## Uniform derivative control

In either variable separately, with the other variable fixed and real,
the function is holomorphic in disks centered on the rectangle. The
radii used below are $d_r=1/25$ and $d_t=3/50$. On both kinds of disk
the modulus is at most 38.

For $r$ replaced by a complex $z$, use the Gaussian integral over the
ball to define $q(z)$. The phase of each integrand is bounded in
absolute value by

$$
(R+1+d_r)d_r/\sigma^2<3/2<\pi/2.
$$

Hence $\Re q(z)>0$. Its modulus is at most
$\exp(d_r^2/(2\sigma^2))<1.01$, by comparison with the real Gaussian
at $\Re z$. Since $\Re(1/q(z))>0$, both powers of the real distribution
values have modulus at most one. Thus $|f|\le3(R+d_r)^2\,1.01<38$.

For a complex perturbation $z$ of a real $t$ by at most $d_t$, integration
on a straight segment gives

$$
|\Phi(\pm z)-\Phi(\pm t)|
 \le d_t\phi(t)\exp(Td_t+d_t^2/2)
 < 2d_t(1+T)\Phi(-t)<\Phi(-t).
$$

Indeed $\Phi(-t)-\phi(t)/(1+t)$ decreases to zero, with derivative
$-t\phi(t)/(1+t)^2$. Both exponential estimates above follow from
$\exp(x)\le1/(1-x)$ on $0\le x<1$. Consequently both perturbed
distribution values have positive real part and modulus less than one.
Use the principal logarithm. The exponent $1/q(r)$ is real and positive,
so $|f|\le 3R^2<38$. Cauchy's inequalities in either variable give
$|\partial^j f|\le 38\,j!\,d^{-j}$ with its corresponding radius $d$.

## Rational quadrature with no root accuracy assumption

Divide the radial and normal intervals into 70 and 90 equal panels,
respectively. Map each panel of width $h$ from $[-1,1]$. Write
$\langle p\rangle=\frac12\int_{-1}^1p(x)\,dx$. The sixteen rational
nodes $x_i$ in `rule()` are close to Gauss nodes. Their positions define the
rule exactly. Set

$$
p(x)=\prod_i(x-x_i),\quad l_i(x)=\prod_{j\ne i}\frac{x-x_j}{x_i-x_j},
\qquad C=\langle p^2\rangle,
$$

$$
B_i=\langle(x-x_i)l_i^2\rangle,\qquad
A_i=\langle l_i^2\rangle-2l_i'(x_i)B_i .
$$

The degree-31 Hermite interpolant of a function $g$ has average
$\sum_i(A_i g(x_i)+B_i g'(x_i))$. This follows by matching each value
and derivative with the polynomial basis just displayed. The program
also checks every monomial through degree 31 exactly. By repeated Rolle's
theorem, the pointwise interpolation error is bounded by
$p(x)^2\sup|g^{(32)}|/32!$. For example, at a point off the nodes,
subtract the interpolant and a multiple of $p^2$ chosen to make the
remainder vanish there. Its 32nd derivative has a zero, by counting the
doubled nodes.

We keep only the value weights. They are positive and sum to one.
For $g$ the pullback of $f$ to a panel, the error in its **mean**
is at most

$$
38\left[ C\left(\frac h{2d}\right)^{32}
       +\left(\sum_i|B_i|\right)\frac h{2d}\right].
$$

The two ratios are $5/8$ and $2/3$. Exact rational checks give
$C<3.61\cdot10^{-10}$ and $\sum_i|B_i|<10^{-20}$. Both the true
average and the value rule have norm one on bounded real functions,
so the two errors add for the product rule. The program verifies that
their sum is below $10^{-13}$ for the rectangle mean.

## One-sided arithmetic at the nodes

All proof quantities are integers or rational numbers.

* Machin's formula for $\pi$ uses 160 terms of each alternating
  arctangent and the next term as a remainder bound. Integer square
  roots enclose $1/\sqrt{2\pi}$.
* The scale $H=2^{512}$ allows cancellation in the normal functions.
  For $x\ge0$ the series for $\exp(-x^2/2)$ uses the terms
  $(-1)^j(x^2/2)^j/j!$. For $\int_0^x\exp(-y^2/2)\,dy$ multiply each
  term by $x/(2j+1)$. Both are summed through $j=400$ and the next
  term is included on the lower side. Successive absolute terms are
  decreasing at that index since $|x|\le13$. All divisions round
  outwards, and reflection handles negative arguments.
* The two endpoints of $q$ are converted to integers at scale
  $S=2^{144}$. For $p=\Phi(\pm t)$ take an upper endpoint $p_+$.
  Scale $p_+$ by $2^k$ to $y\in(1/2,1]$. A lower bound for $-\log p$
  is obtained from $k\log 2+2\operatorname{atanh}((1-y)/(1+y))$.
  Both this inverse hyperbolic tangent and the one with argument $1/3$
  for $\log 2$ use positive partial sums through degree 99, rounded down.
* Divide this lower bound by the upper endpoint for $q$ and round down
  in units of $2^{-48}$. Cap the resulting exponent at 64. The program
  bounds its negative exponential **above** by splitting the integer
  into four base-$2^{14}$ digits. Table entries start with the bound
  $e^{-a}\le1-a+a^2/2$ for $a=2^{-48}$ and multiply upwards at scale
  $S$. Each successive row uses the preceding base to the power
  $2^{14}$, rounded up. The four entry product is rounded up once more.
* Subtract these two upper bounds from one and take the maximum with
  zero. Multiply by lower bounds for $r^2 q$ and the two positive
  weights. The resulting sum divided by $70\cdot90\cdot S^4$ is a
  lower bound for the value rule on the rectangle mean. Subtract
  $10^{-13}$ and multiply by $RT$ to obtain $I_-$.

The last comparison uses the sixth power
$8(36\pi_-)^2(I_-/\sigma)^6$, where $\pi_-$ is the rational lower
endpoint. The script requires a strict lower bound above 5.09111865.
The output of the calculation is

```text
rectangle 7/2 36/5 nodes 1120 1440
error on rectangle mean below 1/10000000000000
radial integral lower bound times 10^15 260544638854838
normalized value > 5.091118658300
```

This is a one-sided evaluation at the specified scale. No optimality
of that scale is needed.

