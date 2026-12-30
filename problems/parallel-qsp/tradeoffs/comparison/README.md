# One quartic, four exact costs

Take $R(x)=(2x^2-1)^2$. It oscillates between zero and one on $[-1,1]$. How much can we save by allowing a sum of products, negative weights or one more slot?

Each term is a product of squared moduli of affine polynomials, each bounded by one on the interval. A slot can take a constant. Allow uniform error $\delta$ and minimize the **sum of absolute weights** of the terms. For one product this is the square of the amplitude cost $K$.

![Four minimum weights as uniform error ranges from zero to one half. One product costs the most and a signed sum with three slots costs the least.](quartic.svg)

For every $0<\delta<1/2$ all three savings are **strict**. The first three optima can use exactly the same response polynomial. The fourth needs the freedom to change the polynomial inside the error band.

| Representation | Slots | Exact response required | Error $1/4$ allowed |
|---|---:|---:|---:|
| [One product](../linear/README.md) | 2 | $17+12\sqrt2$ | 19.268767 |
| [Positive sum](../positive/README.md) | 2 | $17+12\sqrt2$ | 16.832904 |
| [Signed sum](../signedcost/README.md) | 2 | $9$ | 4.750000 |
| [Signed sum with one more slot](../spares/README.md) | 3 | $9$ | 3.492915 |

The last column is rounded to six decimal places. Even with a sampling rule that uses the weight as its range bound, squaring that range gives just one ingredient in a sufficient trial budget. The number of slots can also affect how many copies, gates and queries each trial uses.

## Compare the first three

For $0\le\delta<1/2$, write

$$
c=1-2\delta,\qquad s=\sqrt{(1-\delta)/c},\qquad r=\min(1,s/\sqrt2).
$$

The results in the [linear](../linear/linear.pdf), [positive](../positive/positive.pdf) and [signed](../signedcost/signedcost.pdf) papers give these respective weights at $R$.

$$
 A=c(1+\sqrt{1+s})^4,\qquad
 P=9c+\delta+8c(1+r+1/r),\qquad B=9c+\delta.
$$

All three attain their minimum on $S=cR+\delta$. The first formula follows by the half-angle identity for the hyperbolic cosine in the linear paper. For the second, take $a=2c/r^2$ and expand

$$
 S=a(x^2-r^2)^2+(4c-a)x^4+(c+\delta-2cr^2).
$$

All three coefficients are nonnegative. Normalizing the two linear factors of the first term costs a multiplier $(1+r)^4$. For the third formula, simply expand $S=4cx^4-4cx^2+c+\delta$ and add the absolute coefficients. The corresponding lower bounds allow other responses in the whole error band.

Clearly $P>B$. To compare the other two, use $\delta/c=s^2-1$ and subtract.

$$
 (A-P)/c=4(2+s)\sqrt{1+s}+8s-8-8(r+1/r).
$$

At $s=1$ this vanishes. It increases strictly for $s>1$, since $r$ increases up to one and then stays there. Thus $A>P$ at every positive tolerance below one half.

## Why the extra slot helps

Write $M(\delta)$ for the signed optimum using three slots. Convex combinations of feasible signed sums give a convex function of the error allowance. At the endpoints, $M(0)=9$ and $M(1/2)=1/2$. The first equality follows because one normalized affine square has sum of absolute coefficients at most one. This bound is preserved under products, so even three slots cannot beat the coefficient sum of the exact response. The second equality follows from the constant $1/2$ and evaluation at $x=0$.

At $\delta=1/12$, put $y=x^2$ and subtract $\delta(1-18y+48y^2-32y^3)$ from $R$. The parenthesis equals $T_3(1-2y)$, with $T_3(z)=4z^3-3z$, hence its absolute value is at most one. The coefficient sum in absolute value drops to $9-35\delta$, strictly below $B=9-17\delta$. The two chords from this point to the endpoints prove $M<B$ throughout the open interval. Keeping $S=cR+\delta$ could never do this, since its coefficient sum is $B$.

For exact values the [spare-slot paper, Section 7](../spares/spares.pdf) gives

$$
 M(\delta)=\begin{cases}
 9-35\delta & 0\le\delta\le1/12,\\
 5-\delta-2t+2/t & 1/12\le\delta\le4/27,\\
 1-\delta+8(1-2v)/(1-3v^2) & 4/27\le\delta\le1/2.
 \end{cases}
$$

Here $t=\sqrt{27\delta/4}$ and $v$ is the unique solution in $[1/3,1/2]$ of $2v^2(1-v)^2=\delta(1-3v^2)$. The left side increases and the right side decreases there. At $\delta=1/2$ all four models can use the constant $1/2$.

## Reproduce the figure

Run the following with standard Python 3.12 in this directory.

~~~sh
python3 -BSO compare.py 1/4
python3 -BSO compare.py 4/27
python3 -BSO compare.py 499/1000
~~~

[The calculator](compare.py) encloses the four formulas at a rational tolerance in $[0,1/2]$ using integer square roots, fractions and bisection. It checks the plotted values on 133 rows and regenerates the SVG in memory for byte comparison. Use `--svg` to send it to standard output. The connecting lines are for reading the plot. The formulas and proof above control the full interval.
