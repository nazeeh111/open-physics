# A ladder with two very different lengths

**In the ideal zero-field DIMPY fit at 70 mK every leg bond and every rung is an entangled two-spin state. No other pair is entangled, at any separation. Yet every pure-state decomposition needs a group containing at least 193 consecutive complete rungs.** A spin at either end of that rectangle has a separable marginal with every spin at the other end. The long group is a property of the decomposition of the full state.

The first part of this statement concerns the graph whose edges are the pairs left entangled after all other spins are discarded. Here are the uniform implications of the calculations.

| Temperature | Required pair edges | Possible additional pair edges |
|---|---|---|
| 70 and 100 mK | Every nearest leg bond and every rung | None |
| 1.5 K | Every nearest leg bond | Rungs |
| Any positive temperature | Depends on the temperature | No edges beyond the nearest bonds |
| 12 K and higher | None certified by this test | Nearest leg bonds only |
| 15 K and higher | None | None |

The last two rows are **exclusions**. A more demanding [separation of the two entire legs](hot-legs.md) holds from 46.1 K upward. The sufficient temperatures do not locate phase boundaries. The results assume one uniform, isotropic, nearest-neighbor spin-half ladder in a zero-field Gibbs state, in a bulk limit of even periodic ladders. No claim transfers to the specimen without those hypotheses or independently justified error limits. In particular [two uncalibrated peaks](limits.md) admit a leg-separable explanation.

[Query](../examples/pair-map.json) · [Result](../reports/pair-map.json) · [Pure rational check](../quantum_ruler/pair_grid.py) · [Finite spectra](../tools/transfer.py) · [Warm limits](../tools/offset_bounds.py)

## 1. Reduce infinitely many displacements to four numbers

Set $x=J_{\rm leg}/k_BT$, $y=J_{\rm rung}/k_BT$, $r=y/x$. In the [energy convention](geometry.md), $u=-A_1-rB_0/2$, where
$$
 A_d=-\langle {\bf S}_{0,A}\cdot{\bf S}_{d,A}\rangle,\qquad
 B_d=-\langle {\bf S}_{0,A}\cdot{\bf S}_{d,B}\rangle .
$$
Translation and leg interchange remove the choice of origin. For either negative dot product $q$, rotational invariance fixes the singlet probability $F=1/4+q$. The pair is separable exactly when $F\le1/2$. Twirling a product realizes all such invariant states. Concurrence is $\max(0,2q-1/2)$. The bipartite sign argument in [the shape proof](geometry.md) makes $A_d\le0$ at positive even $d$, $B_d\le0$ at odd $d$, and gives the reverse inequalities at opposite-sublattice displacements.

The following use of bond reflection is related to the site monotonicity results of [Lees and Taggi](https://arxiv.org/abs/2002.12666). For a plane through two opposing leg bonds, sites in one half and their reflected copies have a positive semidefinite correlation matrix with the sign reversed. The same holds for the plane between the legs. Indeed decompose the Hamiltonian into two time-reversed halves plus matched antiferromagnetic crossings. In the Duhamel expansion each crossing of the negative Hamiltonian is a sum of $J S^\alpha\otimes\Theta S^\alpha\Theta^{-1}$ with $J\ge0$. Inserting operators in the two halves, with one reflected and time reversed, gives a Gram matrix of products of traces at equal histories. Time reversal conjugates the trace and negates each spin. Integrating and adding over the axes preserves positivity.

Consequently the nonnegative odd sequence $A_1,A_3,\ldots,A_{N-1}$ is log convex. For indices $j-1,j$ measured in steps away from a bond plane use the two-by-two minor with diagonal $A_{2j-1},A_{2j+1}$ and common off-diagonal $A_{2j}$. To obtain **odd** off-diagonals use indices $j-1,j+1$ instead. Their minor gives $A_{2j+1}^2\le A_{2j-1}A_{2j+3}$. Reflection around the ring bounds the full odd sequence by $A_1$ and the interior by $A_3$. Zero terms cause no division problem since a positive interior maximum propagates to both neighbors. For any separation up to half the circumference, the centered bond plane bounds the magnitude by $A_d$ for odd $d$, or $\sqrt{A_{d-1}A_{d+1}}$ for even $d$. Either row assignment works. Hence all offsets at least three are bounded by $A_3$. The leg-exchange plane separately bounds every $|B_d|$ by $B_0$.

It remains to bound just $A_1,B_0,A_3,B_2$. At 70 mK the [two nearest lower bounds](thermal.md) give $A_1\ge0.3906861$ and $B_0\ge0.2574995$. The full calculation below gives $A_3,B_2\le0.246$ uniformly over all positive temperatures.

## 2. Two perturbations that preserve reflection

Let $p$ be log partition function per spin. Use the original, unmodified Gibbs state to probe two auxiliary Hamiltonians. In leg units add
$$
 t\sum_{i\ {\rm even},a}{\bf S}_{i,a}\cdot{\bf S}_{i+3,a}
 +z\sum_{i,a}{\bf S}_{i,a}\cdot{\bf S}_{i+2,\bar a}.
$$
Group columns $(2j,2j+1)$. Across an interface, order the spins as the near site on leg $a$ and the far site on the opposite leg. The matrix of couplings to their reflected copies is
$$
 \begin{pmatrix}1&z\\z&t\end{pmatrix}.
$$
It is positive semidefinite for $(t,z)=(0.35,0)$ and $(0.04,0.20)$. Factor it as a sum of squares to obtain matched time-odd connector operators. The Gibbs variational principle and the signs above give
$$
 p_8^{t,z}-p\ \ge\ x(t A_3/2+z B_2)\ \ge\ xc q ,
$$
where $(c,q)$ is $(0.175,A_3)$ or $(0.2,B_2)$ respectively. The factor $1/2$ is needed because only half the starting columns get the third-neighbor bond. Here $p_8^{t,z}$ is the pressure on eight rungs, four cells.

For clarity, in the [column expansion](geometry.md) use the same tensor at every cell, with the connector sign placed on the right. Before that sign, the history matrix $X$ is symmetric under interchange of histories, now by reflection **within** the cell. With $D$ diagonal, $(-1)$ per occupied connector, time reversal gives $\bar X=DXD$. Therefore $Y=XD$ is Hermitian. The periodic partition function is the time-slice limit of $\mathrm{Tr}\,Y^m$ for $m$ cells. For $m\ge4$ its absolute value is at most $(\mathrm{Tr}\,Y^4)^{m/4}$ by monotonicity of Schatten norms. No divisibility by four is needed. For unmodified single-column cells the empty history vector $v$ gives $\langle v,Y^j v\rangle\to Z_j$, the partition function of an open $j$-rung segment. All limits here are taken at fixed spatial sizes first.

## 3. Cover the entire temperature axis

We enlarge the fitted ratio interval to $0.54\le r\le0.62$ in the two perturbed comparisons. For $x\ge8$ bound $p_8^{t,z}(x,r)/x$ from above by its value at 8, since the derivative has the sign of minus the entropy. Bound $p/x$ below by minus a [trial energy](thermal.md). These trial expectation bounds are valid throughout the enlarged interval by the separate bounds on both terms. The pressure upper chord between the two ratios and a fixed affine trial on each side of $4/7$ give ceilings 0.245665 and 0.244716 after dividing the differences by $c$.

For $1\le x\le8$ use steps of $1/8$ in $x$ and $0.01$ in $r$. Each of the 448 cells is a trapezoid in $(x,y)=(x,xr)$. Obtain an affine upper plane $P$ for $p_8^{t,z}-0.246cx$ in the cell. At its two $x$ endpoints take upper chords in $r$, choose the mean of their slopes in $y$, and raise the intercept at each endpoint until both corners are covered. Interpolate the two intercepts in $x$. Convexity of log partition functions in the two linear couplings proves coverage of the full cell.

Set $m_j=Z_j e^{-2jP}$. The crucial test is
$$
 25m_6+20m_5-21m_4-20m_3-4m_2>0.
$$
This is the empty-history expectation of $(W^2-I)(2W+5W^2)^2$ with $W=e^{-2P}Y$, in the time-slice limit. A positive limit forces $\|W\|>1$ with a strict margin for sufficiently many slices. For every fixed even ring the trace of the even power then gives $p>P$, also in the bulk with that margin. This uses no positivity of the eigenvalues of $Y$.

Each $m_j$ is convex in $(x,y)$ by log convexity and the affine shift. Write the left side as $H-K$ with $H,K$ sums of positive terms. At a point of vertex weights $w_i$, convexity gives $K\le\sum w_i K_i$. Applying Jensen at the arithmetic center $o$ using the point with weight $1/4$ and the vertices with weights $(1-w_i)/4$ gives $H\ge4H(o)-\sum(1-w_i)H_i$. Thus
$$
 4H(o)-\sum_i H_i+\min_i(H_i-K_i)>0
$$
suffices. In this combined expression the upper values of $H_i$ enter in **both** places, because the coefficient after selecting a minimizing index is zero there and negative elsewhere. The [pressure ledger](../quantum_ruler/data/ranges.json) gives lower margins 0.01191 and 0.02820 over all 896 tests. The ledger stores integer millionths at inverse temperatures $j/16$ for $j=16,\ldots,128$. Ratio indices are in units of $1/200$. Open entries are total log partition functions and ring entries are per spin.

## 4. The warm end

Here use $p(x,y)$ directly. Its derivatives are $A_1$ and $B_0/2$. At every finite volume each derivative is nondecreasing in its own coordinate. For $x\le X$ compare at $X$ by a forward secant of width $d$. Its numerator is bounded by
$$
 \frac{\log Z^{\rm per}_6(X+d,y)}{12}
 -\frac{\log Z_4(X,y)-\log Z_2(X,y)}4 .
$$
The lower pressure follows by bounding $Z_4/Z_2$ with $\|Y\|^2$ before the slice limit. The analogous $y$ secant has an extra factor two. These finite-volume inequalities pass to limits of the marginals without differentiating a limiting pressure.

| Bond | Own endpoint | Width | Other coordinate and step | Ceiling |
|---|---:|---:|---|---:|
| Leg for $x\le1$ | 1 | 0.25 | 0 through 0.65 by 0.025 | 0.246 |
| Leg from 15 K | 1.145 | 0.105 | 0 through 0.65 by 0.025 | 0.248 |
| Rung from 12 K | 0.815 | 0.085 | 0 through 1.44 by 0.04 | 0.227 |

The only concave contribution to each numerator is $-\log Z_4/4$. The second derivative of log partition function is the Duhamel variance. In the energy eigenbasis its logarithmic-mean weights are at most the corresponding arithmetic means, so the variance is at most the ordinary variance, bounded by a quarter of squared spectral width. Four rung or six leg terms of width one give curvature bounds 1 or 9/4 after division by four. For grid spacing $h$, add curvature times $h^2/8$ before applying the secant factor. The first row covers $x<1$ since then $y\le0.62$. It also bounds all nonzero distances by reflection. The other rows give the distinct thermal exclusions in the table.

## 5. How much local error can the graph tolerate?

If each two-spin marginal is independently within trace distance 0.0033 of its ideal counterpart, no non-neighbor edge can appear. Indeed the partial transpose of a rotationally invariant pair has smallest eigenvalue $\min(1/2-F,(1+2F)/6)$, at least 0.004 on the entire non-neighbor interval. Testing a partially transposed pair against a unit vector is equivalent to testing the original pair against a partially transposed rank-one projector. The projector's spectral width is at most $(1+\sqrt2)/2$ by its two Schmidt coefficients. Thus every eigenvalue stays nonnegative, which implies separability in two by two dimensions. At 70 mK the nearest singlet floors also retain strict excess over one half at this allowance, so the same graph persists. This is a local tolerance assumption about states. A perturbation of an exchange constant in meV is a different kind of error. No global factor size follows from this stability argument alone.

## 6. Recheck

```sh
python3 -S -m quantum_ruler pair-map --temperature .07 --legs opposite --offset 192
python3 -S -m quantum_ruler verify examples/pair-map.json reports/pair-map.json
python3 -S -m quantum_ruler.pair_grid
python -m tools.verify ranges
```

The short run checks the continuum cover **conditional on the pressure ledger**. The last command independently regenerates every finite log bound from the Hamiltonian, including all magnetization sectors. [The spectrum check](numerics.md) encloses each eigenvalue by a basis and residual argument. The new calculation rounds those endpoints outward to units of $10^{-7}$. Shift by a common lower grid value, bound $e^{-s}$ between $(1-s/2^{28})^{2^{28}}$ and $(1+s/2^{28})^{-2^{28}}$ at the first grid step, then multiply with outward rounding in units of $2^{-31}$. Products plus rounding offsets stay below $2^{63}$. The log is enclosed by the positive series for twice the inverse hyperbolic tangent after binary reduction. The shifted moments use a separate $2^{68}$ fixed-point scale with Python integers. The checker must recover bounds within the published intervals. The nearest-bond floors and the large-group claim additionally require the trial, periodic and thermodynamic checks in the [reproduction guide](reproduce.md).
