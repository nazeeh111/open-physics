# Which support cutoffs do finite moments exclude?

Given exact numbers $m_0,\ldots,m_N$, is there a finite positive measure $\mu$
on $[0,r]$ with $m_k=\int x^k\,d\mu(x)$? Optionally, require one more exact
number $S=\sum_{k\ge1}m_k$. This directory gives an executable answer with
a separate rational witness checker.

**Scope.** This is a finite scalar question. Compatibility means *some*
measure realizes the data. The actual measure can have larger support.
Even if the moments came from a positive transfer operator, a single
observable need not see its entire spectrum. Nothing here establishes a
field theory, a continuum limit or a positive mass gap. The [open problem](../README.md)
and the [original verification record](../audit/README.md) are unchanged.
This addendum is separate from the locked release.

## First result

From the repository root, use Python 3.10 or newer. No packages or downloads
are needed. The producer writes JSON to standard output. The checker takes
the original question separately.

~~~sh
python3 -B -I -S moments/solve.py moments/examples/ratios.json
python3 -B -I -S moments/solve.py moments/examples/edge.json |
  python3 -B -I -S moments/check.py moments/examples/edge.json -
python3 -B -I -S moments/test_moments.py -v
~~~

| Question | Checked result | What to inspect |
|---|---|---|
| [Do adjacent ratios suffice?](examples/ratios.json) | `excluded` at $7/10$ | A squared linear polynomial with a negative weighted pairing |
| [Does the tail sum matter?](examples/boundary.json) | `compatible` at $3/4$ | A two-dimensional realization with the exact additional constraint |
| [Can finite data hide support approaching one?](examples/edge.json) | `compatible` strictly below one | A three-dimensional realization of data from an explicit continuous measure reaching one |

For the third example the short checker output reports `excluded_through`
of `442995/524288` and `realized_at` of `886005/1048576`. The least compatible
cutoff lies strictly above the first and at most the second.

## Ask an exact question

~~~json
{
  "moments": [1, "1/2", "5/16"],
  "cutoff": "3/4",
  "tail_sum": "5/3",
  "bits": 12
}
~~~

* Supply 1 to 24 consecutive moments beginning at order zero. The mass
  need not be normalized. Use JSON integers or strings of the form `"p/q"`
  with positive denominator. The optional minus sign belongs on the numerator.
  Decimal approximations and uncertain observations require a separate model.
* `cutoff` lies in $[0,1]$. With `tail_sum` present it must be **strictly
  below one**. This sum excludes lag zero and includes every positive lag
  once. Do not replace it by the sum of the displayed finite prefix.
* `bits`, from 0 to 48, defaults to 0. If the proposed cutoff works, a
  positive value requests a bracket of width at most $r/2^{\rm bits}$
  on the **smallest compatible cutoff**. An exact realization at zero
  settles the question without a lower witness. This is a bisection budget,
  independent of the arithmetic precision. All calculations are rational.
* For a saved certificate, pass its path in place of `-` to [check.py](check.py).
  Use the original request. A SHA-256 over sorted compact JSON binds the
  supplied fields, including their rational spellings. A checksum alone
  provides no mathematical evidence. The checker evaluates both witnesses.
* Exit 0 means the result verified, including an exclusion. Malformed
  inputs or failed checks give exit 2 and a diagnostic on stderr. Compare
  the request and the named certificate field before regenerating anything.
  See [integer conversion limits](#integer-conversion-limits) if a
  short request produces an unusually large certificate.

### Integer conversion limits

Even small inputs can produce long numerators or denominators during
rational elimination. CPython's [integer conversion limit](https://docs.python.org/3/library/stdtypes.html#integer-string-conversion-length-limitation)
applies both when **writing** a certificate and when **reading** it.
The usual default is 4,300 decimal digits per integer. If either command
reports `Integer conversion limit reached`, it exits 2 with empty stdout.
There is no mathematical verdict. The programs never change this setting.

For a reproducible scale example, let $p=10^{16}$ and take 24 moments
$m_i=1/(i+1)+(p+1)/(p(i+1)+1)$ starting at zero, with cutoff one.
These come from the sum of the laws of $U$ and $U^{p/(p+1)}$ for
uniform $U$ on $[0,1]$. Each input numerator and denominator fits
in 64 bits, yet an operator entry contains a 4,365-digit integer.

For **this known example** saved as `request.json`, a finite per-process
limit of 4,500 suffices. Set it on **both** commands. Larger jobs may
need more resources. Keep a finite limit and use a smaller known case
if the required size is unclear.

~~~sh
python3 -B -I -S -X int_max_str_digits=4500 moments/solve.py request.json |
  python3 -B -I -S -X int_max_str_digits=4500 moments/check.py request.json -
~~~

## Three calculations

### A cutoff every adjacent ratio allows

Take equal masses at $1/4$ and $3/4$. The first four moments are
$1,1/2,5/16,7/32$. The largest consecutive ratio equals $7/10$.
Yet for $r=7/10$,

$$
L\big[(r-x)(x-3/16)^2\big]=-9/1280,\qquad L(x^j)=m_j.
$$

Every integrand of this form is nonnegative on $[0,r]$. Thus **no**
positive measure with these four moments can fit this interval. Check
the coefficients in ascending order in the first example's output.

### One more exact constraint

Keep only $1,1/2,5/16$. A cutoff below $5/8$ is impossible since
$r m_1-m_2\ge0$ is necessary. Masses $1/5,4/5$ at $0,5/8$ attain that
cutoff. Now additionally impose $S=5/3$. Introduce $\nu=\mu/(1-x)$.
Its moments are $8/3,5/3,7/6,41/48$. The matrix
$[r\nu_{i+j}-\nu_{i+j+1}]_{i,j=0}^1$ has determinant
$(r-1/4)(r-3/4)/3$. Its top-left entry requires $r\ge5/8$.
Consequently $r\ge3/4$. The original equal-mass pair realizes equality.

### A continuous example and its finite alternative

The probability density $2(1-x)$ on $[0,1]$ has
$m_k=2/((k+1)(k+2))$ and $S=1$. It assigns positive mass arbitrarily
close to one. Supply just $m_0,\ldots,m_3$ and $S$. The transformed
moments are $\nu_k=2/(k+1)$ for $0\le k\le4$. Positivity of the
$x(r-x)$ test on linear polynomials requires

$$
\begin{pmatrix}
r-2/3 & 2r/3-1/2\\
2r/3-1/2 & r/2-2/5
\end{pmatrix}\succeq0.
$$

Its determinant is $(10r^2-12r+3)/180$. The first diagonal entry
excludes the smaller root. At $(6+\sqrt6)/10$ both diagonal entries
are positive and the determinant is zero. The ordinary moment matrix
is positive because it comes from $2\,dx$. By the even-order construction
below, the larger root is the smallest compatible cutoff. The rational
bracket in the checker output contains it. **This is not the edge of the
initial continuous measure**, whose support reaches one.

## Why the witnesses decide the question

For the optional tail sum and $r<1$, use the finite measure
$d\nu=d\mu/(1-x)$. Its moment list $y$ is determined by

$$
y_0=m_0+S,\qquad y_{j+1}=y_j-m_j,\quad 0\le j\le N.
$$

Conversely, $d\mu=(1-x)d\nu$ recovers all supplied moments and
$S=\int x\,d\nu=y_1$. At $r=1$ an atom of $\nu$ at one could survive
in $y_1$ but disappear from $\mu$. For instance, $m_0=1,m_1=0,S=1$
would pass that relaxed transform with $\nu=\delta_0+\delta_1$,
although the original data are inconsistent. The reader refuses this
endpoint whenever $S$ is supplied. Without a tail sum, set $y=m$.

### Independent acceptance

The [checker](check.py) imports no producer code.

* **Exclusion.** Expand $g(x)p(x)^2$ over the rationals for
  $g\in\{1,x,r-x,x(r-x)\}$. Its degree may not exceed the supplied
  order of $y$. Verify that its exact pairing with $y$ equals the
  listed negative number. Each allowed factor is nonnegative on
  $[0,r]$. Excluding $r$ also excludes every smaller cutoff.
* **Realization.** Let $D$ be the diagonal matrix of positive
  `weights`, $T$ the rational `operator` and $v$ the `start` column.
  Check symmetry and positivity of $DT$ and $rD-DT$, then compute
  $v^\top D T^k v$ for every required order. In the tail-sum case
  compare successive differences and the first positive moment directly
  with the original data. The empty realization denotes the zero measure.
  The finite spectral theorem for $D^{1/2}TD^{-1/2}$ gives the required
  positive measure on $[0,r]$ using $D^{1/2}v$. No eigenvalue or square
  root needs to be rounded. The diagonal entries of $D$ define the inner
  product. The atomic masses can differ from them.

Positive semidefiniteness is tested by exact Schur complements.
A zero diagonal forces its whole row to vanish by the two-coordinate
quadratic form. The checker rejects a nonzero such row. This also
covers singular endpoint cases.

### Moment rank and ambient dimension

For a compatible witness, `dimension` is the size $q$ of the supplied
operator. The checker computes `moment_rank` separately from the input.
It uses the full Hankel matrix $H=[y_{i+j}]_{0\le i,j<h}$ where
$h=\lfloor n/2\rfloor+1$ and $n$ is the highest order of $y$.
When the question includes a tail sum, this is the transformed list
**before** taking differences. The rank counts strictly positive
Schur pivots with exact arithmetic.

This is the Gram matrix of $v,Tv,\ldots,T^{h-1}v$ in the $D$ inner
product. Since the certificate requires $q\le h$, these vectors span
the cyclic space. The first dependence makes their span invariant
under $T$. Hence the rank is the dimension visible from $v$.
A zero eigenvalue can contribute a direction to this space.
The zero measure has rank zero.

The producer checks that it uses exactly this many dimensions. The
independent checker also accepts valid redundant realizations within
the size bound and checks positivity on **all** dimensions. For example,
with identity weights, $T=\operatorname{diag}(0,1)$ and $v=(1,0)$
realize moments $1,0,0$ at cutoff one. The checker reports dimension
two and moment rank one. The extra direction contributes no mass.

### Construction, including even order and singular matrices

Write $n$ for the highest supplied order of $y$, $d=\lfloor n/2\rfloor$
and $H=[y_{i+j}]_{0\le i,j\le d}$. For odd $n=2d+1$ let
$K=[y_{i+j+1}]_{0\le i,j\le d}$. Test

$$
H\succeq0,\qquad K\succeq0,\qquad rH-K\succeq0.
$$

Each failed test gives one of the polynomial exclusions. To construct
a realization when the tests pass, quotient the polynomial space of
degree at most $d$ by the kernel of $H$. Since $0\le K\le rH$, the
form $K$ descends to this quotient. It defines the self-adjoint map
$T$ by $\langle p,Tq\rangle_H=p^\top Kq$. The Hankel identities give
$T[x^i]=[x^{i+1}]$ for $i<d$. Starting with $v=[1]$, this reproduces
the moments through order $2d$ by pairing powers of $T$. The final
entry of $K$ reproduces order $2d+1$.

For even $n=2d$, set $B=[y_{i+j+1}]_{0\le i,j<d}$,
$J=[y_{i+j+2}]_{0\le i,j<d}$. Test $H,B,rB-J$ for positivity.
Let $E$ embed the last $d$ coordinates into the space of dimension
$d+1$, so $C=HE$ and $J=E^\top H E$. Then

$$
\begin{pmatrix}rH&C\\ C^\top&B\end{pmatrix}\succeq0 .
$$

Indeed, for $r>0$ complete the square in the first variable, leaving
$B-J/r$. At $r=0$, $J=0$ forces $C=0$. Choose a $B$-orthogonal basis
$p_i$ modulo its kernel with squared norms $b_i>0$. Set
$R=\sum_i p_i p_i^\top/b_i$. Thus $BRB=B$ and $RBR=R$.
Block positivity implies $\ker B\subseteq\ker C$, hence $CRB=C$.

Take $K=CRC^\top$. Its first $d$ rows agree with $C^\top$ because
the first $d$ rows of $C$ are $B$. Its only new entry is the
bottom-right one. Substituting the second variable $-RC^\top u$
in the block inequality gives $u^\top(rH-K)u\ge0$. Also $K\succeq0$.
This reduces the question to the odd case. For $d=0$ the same
construction uses $K=0$.

[solve.py](solve.py) uses rational orthogonalization for these forms.
If a candidate $p$ has square zero yet $b=(Ap)_j\ne0$ for a tested
matrix $A$, the vector $e_j-(A_{jj}+1)p/(2b)$ has square $-1$.
That gives a witness even without a negative diagonal pivot. Matrix
positivity depends continuously on the endpoint and feasibility is
monotone, so bisection brackets the least feasible endpoint whenever
the original cutoff passes.

## Coverage and references

[Tests](test_moments.py) compare 2,343 small cases with explicit
principal-minor formulas. They check the endpoint examples, zero and
singular measures, modified witnesses and malformed jobs. For the four
[retained examples](../spectral_control.py) the test takes only the
previously computed tail mass, reconstructs the exact moment and
tail-sum constraints, and separately certifies the original and the
residual compact measures. The original files and hashes stay fixed.

This uses classical truncated moment theory. See
[Curto and Fialkow on singular Hankel matrices](https://hjm.math.uzh.ch/v017n4/0603CURTO.pdf),
[their compact-interval criterion, Proposition 3.9](https://cs.newpaltz.edu/~fialkowl/files/rhpub.pdf)
and [Lasserre on support bounds from moments](https://arxiv.org/abs/1011.0138).
[Gaussian quadrature](https://dlmf.nist.gov/3.5) gives a related
spectral construction. The rational certificates avoid requiring explicit
algebraic nodes. These are finite computations with a mathematical
argument, outside the original Lean build.
