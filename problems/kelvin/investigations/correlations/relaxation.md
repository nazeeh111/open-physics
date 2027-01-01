# The exact loss from fractional block covers

Consider the [two-point graph formula](multicut.md). Its variables
may be taken to be one number \(\lambda_B\) for every nonempty block
\(B\) of at most \(m^3\) sites. Impose
\[
 \lambda_B\ge0,\qquad \sum_{B\ni i}\lambda_B=1\quad\text{for every site }i .
\]
With integer variables these constraints describe precisely the desired
partitions. Dropping integrality allows fractional covers by blocks.
The pair disagreement of the relaxation is
\[
 d_{ij}=1-\sum_{B\ni i,j}\lambda_B
       =\frac12\sum_B\lambda_B
          |{\bf1}_{i\in B}-{\bf1}_{j\in B}|.
\]
It therefore already satisfies every homogeneous linear inequality valid for
cuts. The same variables specify a nonnegative joint distribution of
all members of the block of any chosen site. This enforces the exact
size cap on each possible block.

Let \(M_{\rm frac}\) be the minimum of the same linear graph objective
with these fractional covers. Put
\(R=(3/(4\pi))^{1/3}\), \(c=3/R=(36\pi)^{1/3}\).
For \(L\ge2\), \(r=R-\sqrt3 h/2>0\), and \(0<2ca\le1\), we have
\[
 \boxed{\displaystyle
 (c-6/L)\left(1-\frac87(2ca)^{1/8}\right)
 \le M_{\rm frac}
 \le \frac3r\left(1+\frac{7\sqrt3 h}{12a}\right).}
 \tag{1}
\]
In particular along any scales with \(L\to\infty\), \(a\to0\),
\(h/a\to0\),
\[
 M_{\rm frac}\longrightarrow c,\qquad
 M\longrightarrow K_3,\qquad
 \frac{M}{M_{\rm frac}}\longrightarrow\frac{K_3}{c}.
\]
Thus the fractional model loses the full gap between a ball and a
space-filling partition. Strict positivity of this loss follows, for
example, from the independent [contact estimate](../../proofs/contact.md).
No assumption about a minimizing tiling enters (1).

## Upper bound by translated balls

For each center \(z\) on the torus take the block consisting of all
grid centers at torus distance at most \(r\) from \(z\). The corresponding
union of voxels lies in the ball of radius \(R\), so every block obeys
the cap. Give each nonempty block weight equal to the physical volume
of centers producing it divided by \(|B_r|\). For a fixed grid site
the selected centers cover exactly one radius-\(r\) ball in center
space, proving the coverage constraint.

The probability weight lost on a pair of grid sites is at most
\(3|v|/(4r)\) for any lift \(v\) of their displacement. Indeed the
intersection of the two balls on the torus contains the projection of
their Euclidean intersection for this lift. Either radius-\(r\) ball
projects injectively up to null sets, and the ball overlap formula
gives the assertion. For a displacement between arbitrary points of
voxels, replacing both points by their grid centers costs at most
\(\sqrt3 h\) in length. The upper bound now follows by integrating
against the two moments of \(J_a\) in equation (7) of the graph formula.

## Lower bound by scalar smoothing

View each block \(B\) as its union of voxels. Continue using normalized
torus volume \(dx\). Define the fractional displacement disagreement
\[
 D(v)=\frac12\sum_B\lambda_B
       \int|{\bf1}_B(x)-{\bf1}_B(x+v)|\,dx.
\]
The quantities \(d,N_s,Q_s,\mathcal E_a\) in the graph formula are
linear in \(D\). Applying that formula's triangle inequalities separately
to each binary indicator gives \(Q_s\ge N_s\).

Let \(f_B\) be the ball average of \({\bf1}_B\) at radius \(s\).
Applying (2) of the graph formula to each binary partition, with the
factor \(1/2\) just displayed, gives
\[
 N_s\ \ge\ \sum_B\lambda_B\int|\nabla f_B|\,dx .
\]
For a single block we claim
\[
 \int |\nabla f_B|\,dx+\frac6L\int f_B\,dx
     \ \ge\ c\int_B f_B\,dx.
 \tag{2}
\]
Cut at a uniformly translated fundamental cube and extend the restriction
of \(f_B\) by zero to all of space. The expected extra variation, divided
by \(L^3\), is \(6/L\) times the normalized mean. At each threshold \(t\)
the ordinary Euclidean isoperimetric inequality gives perimeter at least
\(c\,|\{f_B>t\}|^{2/3}\), using physical volumes in the cut cube.
This dominates \(c\,|B\cap\{f_B>t\}|\) because \(B\) has physical
volume at most one. Integrate in \(t\), divide by \(L^3\), and average
the cut to obtain (2).

The weighted sum of \(\int f_B\,dx\) is one. The weighted sum of
\(\int_B(1-f_B)\,dx\) equals the average of \(D\) over the radius-\(s\)
ball by translation invariance. As in the graph formula this is at most
\(2sN_s\). We conclude
\[
 Q_s\ge N_s\ge\frac{c-6/L}{1+2cs}.
\]
Finally mix over \(s\) with probability density
\(a^{1/8}/(8s^{9/8})\) on \(s\ge a\). The mean of
\(\min(1,2cs)\) is bounded above by \(\frac87(2ca)^{1/8}\), by splitting
at \(s=1/(2c)\). This proves the lower bound.

The assertion concerns this fractional cover and its single-block
marginals. It places no such limit on relaxations enforcing joint
compatibility between different blocks. The [hexagonal test](obstruction.md)
is an explicit two-point inequality detecting that distinction.
