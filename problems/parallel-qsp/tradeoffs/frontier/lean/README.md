# Finite endpoint envelopes in Lean

This project verifies the finite maxima and the weighted overlap argument in the companion paper. The inputs are a width, prefix thresholds and finite weighted rows. The output is a sharp coefficient for the finite one-end and two-end problems. The proof also identifies every maximizing one-end threshold.

All formal statements concern finite quantities. They do not establish the analytical estimates for polynomial factors, the realization of the profiles by a root allocation, or any asymptotic result.

## The one-end problem

Fix an integer $k\ge2$. We number the coordinates by $r=0,\ldots,k-1$, so the paper's index $j$ is $r+1$. The interior allowance and a prefix vertex are

$$
 \beta_r=\frac{r}{2k},\qquad
 v_r(d)=\frac{d}{k}-\mathbf1_{r<d},
 \qquad 0\le d<k.
$$

The one-end quantity is the sum over coordinates of the larger of these two numbers. Theorem `Frontier.B_maximum` proves

$$
 \max_{0\le d<k}\sum_{r=0}^{k-1}\max(\beta_r,v_r(d))=
 B_k=\frac{c(c-1)/4+c(k-c)}{k},
 \qquad c=\left\lceil\frac{2(k-1)}3\right\rceil.
$$

The threshold `Frontier.cut` uses natural-number division $(2k)/3$. Theorems `cut_ceiling` and `cut_spec` identify it with the ceiling and prove it is the least nonnegative integer satisfying $3c\ge2(k-1)$. Theorem `single_equal` says that the only maximizing thresholds are $c$, and also $c+1$ precisely when $k\equiv1\pmod3$. For $k\ge2$ that second case starts at $k=4$. At $k=1$ the auxiliary definitions still give the correct unique admissible threshold zero and value zero.

A useful exact version of the coefficient calculation is `B_normalized`,

$$
  \frac{B_k}{k}=\frac13-\frac1{6k}
                  -\frac{\mathbf1_{k\equiv1\pmod3}}{6k^2}.
$$

The theorem `half_le_B` gives $\lfloor k^2/4\rfloor/k\le B_k$.

### How the calculation works

In `OneEnd.lean`, `one k d` is the integer score obtained by multiplying the original quantity by $2k$. In particular

$$
 S_k(d)=\sum_{r=0}^{k-1}\max\{r,\,2d\,\mathbf1_{r\ge d}\}.
$$

When $2d\le k$ we have $2S_k(d)=k(k-1)+d(d+1)$. When $k\le2d+1$ we have $2S_k(d)=d(d-1)+4d(k-d)$. At the upper end the forward difference of $S_k$ is $2(k-1)-3d$. Below the break the forward difference is $d+1$. This proves strict increase before the designated cut and strict decrease after the possible tie. The proof uses integer differences throughout, so a decreasing step keeps its sign.

## The two-end problem

Theorem `Frontier.D_maximum` strengthens the finite upper bound by proving attainment as well. With $D_k$ denoting the two-end coefficient before division by $k$, it gives

$$
 \max_{0\le c,d<k}\sum_{r=0}^{k-1}\max(\beta_r,v_r(c),v_r(d))
   =D_k=\frac{\lfloor k(3k-1)/4\rfloor}{2k}.
$$

An attaining pair is $c=\lfloor k/2\rfloor$ and $d=\lfloor(k+c)/2\rfloor$. For the proof, first order the two thresholds. The integer two-end score $S_k(c,d)$ splits as

$$
 S_k(c,d)= S_k(d)+S_d(c)-S_d(d)\qquad(c\le d).
$$

The bonus $S_d(c)-S_d(d)$ increases weakly with $d$. The proof can therefore reduce to $k\le2d+1$ and then choose the one-end maximizing $c$ for width $d$. For $d\le2c+1$ as well, the exact identity in `sq_identity` is

$$
 k(3k-1)-4S_k(c,d)=(2c-k)(2c-k+1)+2(2d-k-c)^2.
$$

The product of consecutive integers is nonnegative. At the displayed attaining pair the right side is zero or two, giving the exact floor.

## Mixtures and overlap

`Frontier.Profile` means a finite convex combination of the $k$ vertices. Theorems `one_profile` and `two_profiles` extend the vertex maxima to these profiles. Theorem `profile_excess` proves the coordinate inequality

$$
 \max(0,(N+1)v_r/2-N\beta_r)\le \max(0,v_r-\beta_r)
                 \qquad (N\ge1)
$$

using $v_r\le2\beta_r$ for a profile. The parameter $N$ may be real.

For `Frontier.clearance` take nonnegative weights $w_i$ summing to one on a finite index set $0\le i<n$. Give each cell a pair of profiles $u_i,v_i$. Let $C\subseteq A$ be sets of indices such that $u_i=0$ off $A$ and $v_i=0$ off $C$. Write $x,y$ for upper bounds on the total weights of $A,C$ respectively. In the paper these correspond to the longer and shorter active portions after zero extension. Define $E_r(u)=\sum_i w_i\max(0,u_{i,r}-\beta_r)$. With $a_k=(k-1)/(4k)$ the result is

$$
  \frac1k\sum_r\left[\beta_r+\max(E_r(u),E_r(v))\right]
  \le a_k+x(B_k/k-a_k)+y(D_k/k-B_k/k).
$$

The left side first sums over the cells, then takes a maximum separately in each coordinate. The proof bounds it by the weighted sum of the cellwise maxima. On $C$ use the two-end optimum, on $A\setminus C$ the one-end optimum, and elsewhere the sum of the interior allowances. The monotonicity step uses $(k-1)/4\le B_k\le D_k$.

## Checks and replay

The module `Acceptance.lean` independently states the one-end maximum, the exact equality condition, the two-end maximum and the convex two-profile bound in terms of the raw real coordinates. The module `Witnesses.lean` includes the following checks.

| Width | Leftmost optimum | $B_k$ | $D_k$ |
|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 |
| 2 | 1 | $1/2$ | $1/2$ |
| 3 | 2 | $5/6$ | $1$ |
| 4 | 2 | $9/8$ | $11/8$ |
| 7 | 4 | $15/7$ | $5/2$ |

Widths four and seven have a second optimum immediately after the displayed one. At width five replacing the ceiling by the floor gives a strictly smaller one-end score. A width-four example uses length bounds $2/3,1/3$ and checks the unnormalized interpolated value $13/12$.

Use Lean 4.19.0, its corresponding mathlib v4.19.0, and Python 3.9 or later. The Lake manifest pins mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records its dependencies. If the pinned compiler and compiled dependencies are already available on `PATH` and `LEAN_PATH`, run

~~~sh
python3 -BSO audit.py
~~~

With a standard Lake installation, the equivalent sequence is

~~~sh
lake exe cache get
lake env python3 -BSO audit.py
~~~

The checker uses only the Python standard library. It rebuilds every local module in a fresh directory with warnings promoted to errors. It checks the printed transitive dependencies of all 114 named declarations, compares the individual sets with `dependencies.json`, and permits only `propext`, `Classical.choice` and `Quot.sound`. It requires rejection of an altered theorem claiming $B_4=1$ in place of $9/8$. The compiler and supplied mathlib objects are trusted inputs. The checker verifies the pin in the package graph and does not rebuild external libraries.


### Independent arithmetic checks

Use `python3 -BSO check_envelopes.py` to enumerate every threshold pair at widths 1 through 64 from the original signed vertex coordinates. This also checks weighted profile examples with exact rational arithmetic. If the paper's software is present as a sibling directory, `python3 -BSO check_envelopes.py ../software/budgets.txt` additionally compares every displayed row for widths 2 through 10 with this independent enumeration. These examples exercise the formulas. The all-width statements are proved in the Lean modules.
