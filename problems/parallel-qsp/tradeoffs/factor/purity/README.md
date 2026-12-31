# The worst spectrum for a Gaussian purity window

For the [fixed polynomial](../polish/purity.json), the worst error in the measured trace occurs at **rank four**. The largest eigenvalue is about 0.807744. The other three eigenvalues are equal. This result reduces the sufficient range budget from 17,363 to **12,288 trials** for the same unit-cost split. A minimax constant adjustment reduces it to **12,043**.

[Read the illustrated note](purity.pdf) · [Get the complete source archive](arxiv/purity.tar.gz)

These numbers use independent ideal trials, absolute error 1/40 and failure probability 1/20. They are upper guarantees for a specified estimator. A different estimator, variance bound or polynomial can change them.

## The two errors

Let $c=1/4$, $\tau=8.6371$ and $G(t)=\exp(-\tau(t-c)^2)$. The target is $\operatorname{Tr}(\rho^2 G(\rho))$. The factorization implements the [normalized squared polynomial](../POLISH.md#a-windowed-purity-measurement) $R$. Write

$$
 d(t)=G(t)-R(t),\qquad g(t)=t d(t),\qquad f(t)=t^2d(t).
$$

The uniform polynomial error is $\max_{[-1,1]}|d|$. A density operator has nonnegative eigenvalues $t_i$ summing to one. Its signed trace error is $B(\rho)=\sum_i f(t_i)$. These two maxima differ.

| Maximum | Certified interval |
|---|---|
| Uniform response error | $[0.00083548004431622,\,0.00083548004431623]$ |
| Absolute trace error over all density operators | $[0.00049639327394555,\,0.00049639327394556]$ |

**The maximizing spectrum is unique up to order and additional zero eigenvalues.** It is $(x,(1-x)/3,(1-x)/3,(1-x)/3)$ where

$$
 0.8077437637185500\le x\le0.8077437637185502,\qquad
 f'(x)=f'((1-x)/3).
$$

The scalar peak occurs at $t$ in $[0.7314661127597320,0.7314661127597321]$ and at the reflection of this point about $c$. The state with four eigenvalues $1/4$ gives zero trace error.

## Reproduce the calculation

Run from this directory. The two checks use only Python's standard library. The first proves continuous estimates with outward integer interval arithmetic. The second works directly with the original 256 squared distances and verifies concrete spectra without importing the first program.

~~~sh
python3 -BSO check.py
python3 -BSO challenge.py
~~~

[Expected verification output](expected.txt) · [Interval proof](check.py) · [Direct evaluations](challenge.py)

The checker reads the input and both rows in [the existing certificate](../polish/purity.proof.json). It checks the data needed for the pair split independently. Run the full allocation checker as well for the other certificate fields. The choice of bias reserve is external to that checker.

~~~sh
python3 -BSO ../factor.py verify ../polish/purity.json ../polish/purity.proof.json --exact --tail 0.00049639327394556
~~~

## Why rank four wins

All terminating decimals below denote exact rationals. The interval calculation proves the following inequalities on the entire indicated intervals. The proof method for these finite comparisons is given below. Put

$$
 l=0.000496393,\quad u=0.000496407,\quad
 b=0.00000654,\quad a=0.0000009,\quad J=[0.806,0.810].
$$

The spectrum with $x=0.807744$ and three equal smaller entries has signed error strictly greater than $l$. We need only consider spectra whose absolute error exceeds $l$.

### Step 1. Locate the large eigenvalue

On $[0,0.5]$ one has $|g|\le0.000131$. If all entries are in that interval, then $|\sum f(t_i)|\le\sum t_i |g(t_i)|\le0.000131$. Otherwise there is a unique largest entry $x>0.5$.

For a bound $|g(t)|\le v$ valid on $0\le t\le 1-x$, the triangle inequality gives

$$
 |B(\rho)|\le |f(x)|+(1-x)v.
$$

The checker proves the following bounds. The last three rows use $|g|\le b$ on $[0,0.3]$.

| Range of $x$ | $v$ | Upper bound on $\lvert f(x)\rvert+(1-x)v$ |
|---|---:|---:|
| $[0.5,0.7]$ | 0.000131 | $l$ |
| $[0.7,0.806]$ | $b$ | $l$ |
| $[0.810,1]$ | $b$ | $l$ |
| $J$ | $b$ | $u$ |

Thus $x$ lies in $J$. The remaining mass is between 0.190 and 0.194.

### Step 2. Count the remaining entries

Each remaining entry $t$ costs a nonnegative amount $bt-|f(t)|$ in the preceding upper estimate. Their sum must be strictly below $u-l=0.000000014$. The checker proves

$$
 bt-|f(t)|\ge u-l
 \quad \text{on }[0.003,0.040]\cup[0.071,0.194].
$$

Hence every positive remaining entry is either below 0.003 or strictly between 0.040 and 0.071. Call the first group tiny. On the tiny interval $|g|\le a$. Its total mass $s$ therefore satisfies

$$
 s<\frac{u-l}{b-a}<0.0025.
$$

There must be three or four other positive entries. Two contribute less than 0.142, even before accounting for the remaining mass requirement, and five would contribute more than 0.200.

### Step 3. Reduce to two one-variable maxima

On $[0.040,0.074]$ the checker proves $f>0$, $f'>a$ and $f''<0$. On $J$ it proves $f>0$ and $f''<0$. Move the tiny mass to any one of the three or four intermediate entries. Its increased value of $f$ more than pays for the sum of all discarded absolute contributions if $s>0$, by the mean value theorem. The receiving coordinate remains below 0.074.

Strict concavity now shows that for $m=3$ or $4$ intermediate entries,

$$
 |B(\rho)|\le \Phi_m(x)=f(x)+m f((1-x)/m),
$$

with equality possible only in the absence of tiny positive entries and with all $m$ intermediate entries equal. Conversely, the displayed value is attained by that spectrum. The argument also covers trace-class density operators with countably many positive eigenvalues, since the tiny entries have summable absolute contributions.

On $J$, $\Phi_m''(x)=f''(x)+f''((1-x)/m)/m<0$. In both cases $\Phi_m'$ is positive at the left endpoint and negative at the right. The unique zero is bracketed by 47 bisections with certified signs. The rank-five maximum is in $[0.00049638204602786,0.00049638204602788]$, strictly below the rank-four maximum reported above. This proves the characterization.

## The most negative error

The opposite extreme is much smaller, yet it matters if we want the exact best correction. Its unique nonzero spectrum has two copies each of $c-u$ and $c+u$. The certified intervals are

$$
 0.0122216910016731\le u\le0.0122216910016733,
 \qquad 6.405048393296\cdot10^{-10}
 \le -B_{\min}\le 6.405048393297\cdot10^{-10}.
$$

Here is the proof. Work in units of $p=10^{-10}$. The choice $u=0.0122$ gives signed error below $-6.40p$. Any spectrum beating that threshold has exactly four negative contributions.

* On $[0,0.2]$ the checker proves $d>0$. Each negative entry has weight above $0.2$, so there are at most four. There must be four because $f>-1.76p$ everywhere.
* Put $I_-=[0.234,0.2425]$ and $I_+=[0.2575,0.266]$. For $0.2\le t\le 1$ outside the two intervals the checker proves $f(t)>-1.12p$. One such negative entry and three others cannot beat the witness, since $1.12+3\cdot1.76=6.40$.
* On $[0.2,c]$ we have $f>-1.45p$. One entry in $I_+$ and three in $I_-$ would give more than $-(1.76+3\cdot1.45)p$. Three entries in $I_+$ and the fourth in $I_-$ would require mass at least $3\cdot0.2575+0.234>1$. Thus two lie in each interval.

Both intervals have $f''>0$. The function $2(f(c-u)+f(c+u))$ has one critical point in $0.0075\le u\le0.016$, as proved by endpoint signs and strict convexity. The checker isolates it by bisection and verifies the common tangent slope $v=f'(c-u)=f'(c+u)<0$. At each of the four entries apply the tangent bound in its own interval. If their sum is $s\le1$, their total error is at least $2(f(c-u)+f(c+u))+v(s-1)$. The last term is nonnegative. Every remaining contribution is nonnegative. Strict convexity and the sign of $v$ force equality only at the claimed four entries with no remaining positive mass.

## How the continuous comparisons are certified

### The log expansion

For pair $j$ write $r=4+j/128$ and let $h$ be its imaginary height, zero for even $j$ and $3r/5$ otherwise. For $y=(t-c)^2$ the pair's normalized squared response is

$$
 1-\gamma_j y+\sigma_j y^2,\qquad
 \gamma_j=\frac{2(r^2-h^2)}{(r^2+h^2)^2},\qquad
 \sigma_j=\frac{1}{(r^2+h^2)^2}.
$$

Set $D=25/16$. The checks $0\le \sigma_jD\le\gamma_j$ and $\gamma_jD<1$ prove each pair lies in $(0,1]$ for $0\le y\le D$, with equality to one at zero. Their product is $R$. Both rows consist of whole pairs, so their maxima coincide and the optimum cost is one.

The pair polynomial factors as $(1-\alpha y)(1-\overline\alpha y)$ with $\alpha=(r+\mathrm i h)^{-2}$ and $|\alpha|\le1/16$. Write $A(y)=-\log R(t)-\tau y$. In its Taylor series the coefficient of $y^j$ for $j\ge1$ is the sum of $(\alpha^j+\overline\alpha^j)/j$ over all pairs, with $\tau$ subtracted at $j=1$. Compute the real power sums from $p_0=2$, $p_1=\gamma$ and $p_j=\gamma p_{j-1}-\sigma p_{j-2}$.

The checker keeps degree $p=24$. With $q=D/16<1$, the omitted parts of $A,A',A''$ have absolute bounds

$$
 \frac{256q^{p+1}}{(p+1)(1-q)},\qquad
 \frac{16q^p}{1-q},\qquad
 q^{p-1}\left(\frac{p}{1-q}+\frac{q}{(1-q)^2}\right).
$$

These follow by summing geometric series after termwise differentiation. The derivatives here are in $y$. To avoid subtracting two close exponential enclosures, compute

$$
 d=G(1-\exp(-A)),\quad R=G\exp(-A),\quad
 d_y=-\tau d+RA',\quad
 d_{yy}=\tau^2d+R(A''-2\tau A'-(A')^2).
$$

Thus $d'=2(t-c)d_y$ and $d''=2d_y+4y d_{yy}$. The remaining derivatives follow by the product rule.

### Interval decisions

The endpoints are integers in units of $10^{-30}$. The checker rounds lower endpoints down and upper endpoints up. Exponentials use the two endpoints separately. Divide the argument by 32, apply the Taylor polynomial through order 26 and allow one unit on either side for the tail, then square five times. The divided argument has modulus at most $1/2$, and the tail is at most $2/(2^{27}27!)<10^{-30}$.

For each proposed interval $I$ with midpoint $m$, enclose $h(I)$ by $h(m)+(I-m)h'(I)$ when checking a value bound. Use both signs for absolute values. For derivative and concavity checks use direct interval evaluation. Bisect a cell until every required inequality on it holds. The checker fails on an unresolved cell. The saved run visits 528 cells including internal nodes.

For the scalar error use symmetry about $c$ to work on $[-1,c]$. The checker bounds $|d|$ by 0.000835480 outside $[-0.24,-0.22]$. Inside, $d>0$ and $d''<0$ with a sign change of $d'$. The critical point is bracketed by 51 bisections and has value strictly above the outside bound.

## Resource comparison and a fixed adjustment

At fixed additive error $\eta=1/40$ and failure probability $\delta=1/20$, the range guarantee for the ideal signed trial is

$$
 N(K,b_0)=\left\lceil\frac{2K^4\log40}{(\eta-b_0)^2}\right\rceil .
$$

Here $b_0$ bounds the bias in the **final mean**, and $K$ is the product of the two amplitude norms divided by the norm of the full amplitude. Each trial uses two state copies and parallel query depth at most 256, hence at most 512 walk calls. The following rows use the same polynomial. Only the last row adds a deterministic offset after averaging.

| Bias argument | Reserve | Cyclic trials | Unit trials | Unit copies | Unit walk calls |
|---|---:|---:|---:|---:|---:|
| Original log bound | 0.004386 | 33,586,502,000 | 17,363 | 34,726 | 8,889,856 |
| Quadratic log bound | 0.000851 | 24,473,214,422 | 12,652 | 25,304 | 6,477,824 |
| Uniform polynomial error | 0.00083548004431623 | 24,441,788,080 | 12,635 | 25,270 | 6,469,120 |
| Worst spectrum | 0.00049639327394556 | 23,770,005,988 | 12,288 | 24,576 | 6,291,456 |
| Fixed adjustment | 0.00024819695722520 | 23,295,693,151 | 12,043 | 24,086 | 6,166,016 |

**For the adjusted estimator, add 0.00024819631672036 to the average of the usual signed scores.** Setting a smaller bias parameter by itself would be invalid. This shift does not change the length of the score range.

To see why it works, write $\Gamma=\sum\gamma_j$, $C=\sum(\gamma_j^2/2-\sigma_j)$, $L=\sum\gamma_j\sigma_j$ and

$$
 V=\sum_j\left(\frac{\gamma_j^3}{3(1-\gamma_jD)}
                  +\frac{\sigma_j^2D}{2}-\gamma_j\sigma_j\right).
$$

For $z=\gamma_jy-\sigma_jy^2$, bound $-\log(1-z)-z-z^2/2$ between zero and $z^3/(3(1-z))$. Thus

$$
 (C-LD)y^2\le -\log R-\Gamma y\le Cy^2+Vy^3 .
$$

The checker verifies $C-LD>0$, $V\ge0$ and $\tau\ge\Gamma$. The intermediate quadratic log bound in the table follows by maximizing $y^m\exp(-\Gamma y)$ for $m=1,2,3$. Specifically, the uniform error is at most the larger of $(\tau-\Gamma)/(e\Gamma)$ and $C(2/(e\Gamma))^2+V(3/(e\Gamma))^3$. The checker uses the first eleven terms of the exponential series at one as a lower bound on $e$.

For an implementation with exact norm divisors let $B_+$ and $B_-$ be the positive maximum and signed minimum of $B(\rho)$. After adding a constant $z$ the worst bias is exactly $\max(B_+-z,z-B_-)$. Its minimum occurs at $z=(B_++B_-)/2$, with reserve $(B_+-B_-)/2$. For the printed rule we round both endpoints outward to 17 decimal places before taking the midpoint. The resulting reserve is conservative. The exact minimax reserve and this printed reserve give the **same integer trial counts** in both columns. Thus 12,043 is the smallest integer for the stated unit-split range formula over all fixed additive corrections. This statement concerns this particular guarantee. It says nothing about the actual sample complexity of an unrestricted estimator.

To check the adjusted trial counts, run the following command and remember to add the offset to the measured mean. This command checks arithmetic. It does not operate on experimental samples.

~~~sh
python3 -BSO ../factor.py verify ../polish/purity.json ../polish/purity.proof.json --exact --tail 0.00024819695722520
~~~

The checker reconstructs the cyclic assignment by sorting the sites and alternating. For every site $a+\mathrm i h$, $|a|-1>|h|$, so the second derivative of its log squared distance is negative on the whole interval. Each row has a strictly concave log. An endpoint derivative or 72 exact derivative bisections determine the peak. At a trial point with value $F$ and log derivative $s$, the squared row maximum is at most $F/(1-2|s|)$ if $2|s|<1$, by the tangent line and $\exp(v)\le1/(1-v)$. This gives
$1390.8568365405395104\le K_{\rm cyclic}^2\le1390.8568365405395105$.
Positive series for $\log 40=5\log 2+\log(5/4)$, using $2\operatorname{arctanh}((x-1)/(x+1))=\log x$, enclose every displayed ceiling.

Gate synthesis, noise and state preparation are outside these budgets. When using finite divisors, their implementation bias must be charged as well. The [portable estimator documentation](../README.md#from-a-split-to-an-estimator) explains that separate accounting.


## Build the paper

In a full checkout, run `python3 -BSO build.py` from this directory to verify the seven archive members and recompile the paper in isolation. A working pdfLaTeX installation is required. Add `--match` to require the recorded PDF bytes with the same TeX Live 2026 installation. Use `--write` to regenerate the PDF and archive. The archive itself contains `purity.tex` and two folders under `anc/`. Both mathematical checkers run from `anc/purity/`. The paper links, build script and factorization command in this guide assume a full checkout.
