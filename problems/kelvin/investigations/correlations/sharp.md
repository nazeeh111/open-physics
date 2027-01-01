# Sharpness of the six collinear tests

This note gives two refinements of the [finite graph formula](multicut.md).
First, the six-chord inequality is best possible among all linear bounds
using differences at the same seven points and vanishing to first order
on Euclidean distance. Second, the power used to average the scales can
be increased. We give an exact criterion and a rational bracket for the
threshold. The improved grid has \(O(\eta^{-468/17})\) vertices for
error \(O(\eta)\).

## An optimal linear bound on seven points

Take three noncollinear points \(Y_1,Y_2,Y_3\), their centroid \(G\),
and \(X_i=3G-2Y_i\). For a labeling of these seven points, write
\(D_{pq}={\bf1}_{u(p)\ne u(q)}\) and let \(T\) indicate that the
three \(Y\) labels are different. For three points write
\(\Delta(p,q,r)=D_{pq}+D_{qr}-D_{pr}\).
The sum of the six surpluses in the graph formula is
\[
 S(D)=\sum_{i=1}^3\big[\Delta(X_j,Y_i,X_k)+\Delta(X_i,G,Y_i)\big],
 \qquad \{i,j,k\}=\{1,2,3\}.
\]
It satisfies \(S(D)\ge T\) for every labeling. Also \(S(\ell)=0\)
for the Euclidean length data \(\ell_{pq}=|p-q|\).

**Theorem.** Suppose \(B(D)=\sum_{p<q} b_{pq}D_{pq}\) uses arbitrary
real coefficients on the 21 unordered pairs. If \(B(D)\ge T\) on
every labeling and \(B(\ell)=0\), then \(B\) is a sum of the six
displayed surpluses with **each coefficient at least one**. In
particular \(B(D)\ge S(D)\) pointwise. No symmetry of \(B\) is required.

The condition \(B(\ell)=0\) excludes a first-order cost when the
pair probabilities at short distances are proportional to distance.
Without this condition a pair bound could be much larger than the
three-label effect it is intended to estimate.

**Proof.** Each binary cut has \(T=0\), hence \(B\ge0\) on it. Average
cuts by oriented lines in the plane of the seven points. For a fixed
unit normal integrate over all threshold positions. Each pair is
separated on an interval whose length is its projected distance.
Averaging the normal uniformly gives a positive multiple of \(\ell\).
Therefore \(B(\ell)=0\) forces \(B\) to vanish on every strict halfplane
cut. Each such cut occurs on an open set of directions and thresholds.

Fix \(p\). Sweep a line in a generic direction \(e\) past \(p\).
Subtracting the values immediately before and after it passes \(p\)
gives
\[
 \sum_{q\ne p}b_{pq}\operatorname{sign}(e\cdot(q-p))=0,
\]
where \(b_{pq}=b_{qp}\). Rotate the normal across a direction
perpendicular to a chosen line through \(p\). Only terms on that
line change sign. Thus the sum of the coefficients along one open
ray from \(p\) equals the sum along its opposite ray. A line containing
just \(p,q\) forces \(b_{pq}=0\). On a line containing exactly three
points \(p,q,r\) in that order the two endpoint identities force
\(b_{pq}=b_{qr}=-b_{pr}\).

The only lines containing three or more points are the six in \(S\),
each containing three. One may apply an affine map sending the \(Y\)
points to \((0,0),(3,0),(0,3)\) and check the 35 triples.
Thus \(B\) is a linear combination of the six surpluses. To see the
coefficient bound, take \(Y\) labels \((0,1,2)\). The assignment
\((u(X_1),u(X_2),u(X_3),u(G))=(2,2,1,2)\) gives just the first
midpoint surplus one, with all other surpluses zero. The assignment
\((2,0,1,1)\) gives just the first centroid surplus one.
Permuting indices completes the proof.

## Where the scale exponent stops

Use the densities \(\mu,\nu,\sigma,k\) defined in the graph formula.
For \(\beta>0\), replace the averaging density there by
\(\beta a^\beta s^{-1-\beta}\) on \(s\ge a\). The resulting radial
weight is
\[
 J_{a,\beta}(r)=3\beta a^\beta r^{-2-\beta}
          \int_0^{r/a}t^{1+\beta}k(t)\,dt .
\]
Put \(\alpha=1+\beta\) and \(m_f(\alpha)=\int t^\alpha f(t)\,dt\).
The criterion for \(J_{a,\beta}\ge0\) everywhere is exactly
\[
 m_k(\alpha)=m_\mu(\alpha)
 -(2^\alpha-2)m_\nu(\alpha)
 -(3^\alpha-1-2^\alpha)m_\sigma(\alpha)\ge0.
 \tag{1}
\]
Necessity follows for \(r\ge4a\), where the integral is complete.
Sufficiency is the cumulative moment argument in the graph formula.
The density \(k\) is nonnegative through radius two, and thereafter
each family of signed terms has cumulative moment bounded below by
its total moment. That argument works for every \(\alpha>1\).

There is a unique zero \(\beta_*\) of (1), and
\[
             17/122 <\beta_*<6/43 .
\]
Indeed divide (1) by \(m_\mu\). Both subtracted terms then increase
strictly from zero without bound. To verify this, the logarithmic
derivative of \(m_\mu\) is \(\log 2-1/(\alpha+2)\). For \(f=\nu,\sigma\),
log-convexity of moments bounds the logarithmic derivative of
\(m_f\) at \(\alpha\ge1\) below by
\(\log(m_f(1)/m_f(0))\). The mean lengths are respectively \(56/45\)
and \(13/18\). The logarithmic derivatives of \(2^\alpha-2\) and
\(3^\alpha-1-2^\alpha\) exceed \(\log 2\) and \(\log 3\), respectively,
by direct differentiation. The two ratios consequently have
logarithmic derivatives bounded below by the positive numbers
\(\log(56/45)\) and \(\log(13/12)\).

The test [sharp.py](sharp.py) integrates the polynomial pieces by
rational bounds for integer roots. At the two indicated exponents
the total moments multiplied by \(10^9\) lie in
\((1605673,1605674)\) and \((-363040,-363039)\), respectively.
Run it with the Python standard library and assertions enabled.

~~~sh
python3 -B sharp.py
~~~

The threshold is sharp within the stated seven-point method. Indeed,
on the data \(D_{pq}=\ell_{pq}^\alpha\), \(\alpha>1\), each of the
six collinear surpluses is negative. The theorem above forces any other
pointwise linear majorant with zero first-order cost to give a value
at most \(S(\ell^\alpha)\). This comparison holds before averaging
over the random geometry. In particular, no such substitution can
make the total moment nonnegative above \(\beta_*\) when the same
smoothing, three-point sampling law and power mixture are used.
This conclusion assumes the substituted coefficients are integrable
against the required moments. It places no restriction on methods
using other points or a different rounding estimate.

## Improved finite formula

For \(0<\beta\le\beta_*\), denote by \(M_\beta\) the minimum with the
new radial weight and the same capped blocks. Its kernel has mass
\(21\beta/((1+\beta)a)\) and first moment four. In the upper bound,
the weighted mean of \(\min(1,6\sqrt s)\) is at most
\((36a)^\beta/(1-2\beta)\). Substitution into the two endpoints gives
\[
 \frac{M_\beta-6/L}{1+\frac{63\beta}{2(1+\beta)}h/a}
 \ \le K_3 \le\
 \frac{M_\beta+6/L}{1-(36a)^\beta/(1-2\beta)}
\]
whenever the upper denominator is positive. Taking
\(\beta=17/122,\ a=\eta^{1/\beta}/36,\ h\le\eta a\) and
\(L\ge1/\eta\), with the reciprocal mesh and side rounded up to the
nearest integer, gives width \(O(\eta)\) on a graph with
\(O(\eta^{-3(2+1/\beta)})=O(\eta^{-468/17})\) sites. The fractional
power of rational \(\eta>0\) admits rational enclosures as in the
original formula. No claim of a polynomial optimization algorithm
follows from this bound on the graph size.
