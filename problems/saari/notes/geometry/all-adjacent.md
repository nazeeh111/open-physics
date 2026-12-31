# A finite adjacent zero is impossible for spatial four bodies

**Claim.** Let $n=4$. The finite affine signed distance closure of a spatial Newtonian constant-inertia orbit has no point with exactly two adjacent lengths zero. No genericity assumption is needed. This applies also to an isolated limit or a limit with singular Gram matrix.

Use the definitions, rescaling, and equations (1)–(3) in [the adjacent-boundary proof](adjacent-boundary.md). Take $12,13$ as the two zero lengths. The Gram matrix of the corresponding vectors $u_*,v_*$ is nonsingular since $u_*^2=v_*^2=0$ and $c_*=u_*\cdot v_*=-r_{23,*}^2/2\ne0$. Any arc of signed distances lifting to phase data admits bounded initial positions after a complex orthogonal transformation and finite base change. First realize this nondegenerate plane, then recover the last vector's normal coordinate as a square root. The same gives meromorphic velocities by extending the isometry and applying it to the initial velocities. For existence of one such arc over the proposed limit, take the closure of the phase graph over the affine signed length space with both positions and velocities compactified. Properness supplies a point over that limit. A curve through this point with generic point in the ordinary phase chart gives meromorphic data after normalization. The local equations need only the nonzero pairing of $u_*,v_*$ and that the four remaining lengths be units.

We call the four remaining edges $23,14,24,34$. The leading position lines when the rescaling exponent $\alpha>0$ have
$$
 u_0=A u_*,\qquad v_0=B v_*,\qquad X=q_{4,0}-q_{1,0}
$$
with $A,B,X$ affine and $A(0)=B(0)=1$. Their remaining squared lengths are
$$
 s_{23}=-2c_* AB,\quad s_{14}=X^2,\quad
 s_{24}=X^2-2A u_*\cdot X,\quad s_{34}=X^2-2B v_*\cdot X.
$$
They have weighted sum $MI\ne0$. We use only positive original masses, allowing all signs of the complex roots.

## A cancellation lemma for these affine lines

If $W_0$ is polynomial in $\tau$, then all the leading position velocities vanish.

Indeed $W_0$ is bounded on a branch at infinity and hence constant. Group all nonconstant $s_e$ by equality after normalization at zero. In each group $J$ one has
$$
                          \sum_{e\in J} w_e/r_{e,*}=0.             \tag{8}
$$
Nonconstant nonsquare polynomials of degree at most two in a common square class are proportional, and the square classes separate in the reciprocal identity. Nonconstant squares give rational simple poles which can be shared only within their group. This proves (8). In particular each group has size at least two. For a two-member group the weighted sum of its initial squares is nonzero, since (8) gives a negative real ratio of its signed lengths.

With just one varying group, its weighted sum of initial squares must vanish by inertia. Thus its size must be three, since size four would give $MI=0$. With two varying groups both have size two. We exclude these possibilities as follows.

* Suppose $s_{23}$ is constant. Then $A=B=1$ and only one group of three is possible. Write $X=X_*+\tau D$. Inertia gives $D^2=0$, so their common normalized polynomial is $1+\lambda\tau$ with $\lambda\ne0$. Comparing their linear terms gives $D-\lambda X_*$ orthogonal to $u_*,v_*$ and $2D\cdot X_*=\lambda X_*^2$. Consequently $(D-\lambda X_*)^2=0$, so $D-\lambda X_*=0$ by nondegeneracy of the plane. This contradicts $X_*^2\ne0$ and the last linear identity.
* Suppose $s_{23}$ varies. Interchange 2 and 3 if needed so $A$ varies. At a zero of $A$, $s_{14}=s_{24}$. For one group of three this forces the sole constant edge to be 34. For two groups of two it forces the partner of 23 to be 34, since the other group has nonzero value at this time by $MI\ne0$. In either case $B$ must be constant, as a zero of $B$ would similarly exchange the roles of 24 and 34. Hence $B=1$.
* For two groups it follows that $s_{14}=s_{24}$ identically, since they are proportional and have equal nonzero values where $A=0$. Their common polynomial is affine by the inertia equation and the nonzero weighted sums of the groups. Thus $X'\cdot X'=0$ and $u_*\cdot X=0$ identically. This forces $X'$ parallel to $u_*$, making $s_{14}$ constant, a contradiction.
* For a group of three, write $X=X_0+A D$. As $s_{14},s_{24}$ are proportional to $A$, $D^2=0$ and $u_*\cdot D=0$, so $D=d u_*$ with $d\ne0$. Constancy of $s_{34}$ forces $u_*\cdot X_0=c_*$. The varying squares are $-2c_* A,\,2dc_* A,\,2(d-1)c_* A$. Vanishing of their weighted sum gives $d=(w_{23}+w_{24})/(w_{14}+w_{24})>0$. Relative to the first square the ratios are $-d,1-d$, both nonzero. After division by the first reciprocal, (8) would combine one nonzero imaginary term with two real terms, or one nonzero real term with two imaginary terms. Neither sum vanishes.

No square can therefore vary. As usual, centering and the quadratic coefficients then make the velocity vectors totally isotropic. A nonzero common null direction would have to be orthogonal to both $u_*,v_*$, impossible. This proves the lemma.

## Slow and intermediate scales

The proof in [the adjacent-boundary argument](adjacent-boundary.md) for $\alpha=0$ uses only the nonzero pairing. For $E\to0$ that proof gives either a direct contradiction or $P_0=1$ and a polynomial $W_0$, independently of the genericity conditions. The cancellation lemma now supplies the contradiction to normalization in this latter case. It remains to examine the fast scales $E=1$ and $E\to\infty$.

## Fast scales and the first forced third derivative

Here $n$ denotes an order. Put $E=z^{-n}$, so $n\ge0$, $D=z^{-n-1}$ and $H=z^{n+3}$. Subscripts on series denote coefficients of powers of $z$. A coefficient with index less than zero is zero. All series use the same discrete fractional lattice. By the exact Newton equations the positions through orders strictly below $n+3$ are affine in time. By (2), $P_j,Q_j$ are polynomials of degree at most two through orders strictly below $n+1$. Set $p=P_0=Q_0$ and write $C=C_0=c_* AB$, $K=K_0=c_*(A'B-AB')$ in expressions for leading terms. Then $p(0)=1$. Equation (3) gives
$$
 Z_j'''=0\quad(j<n),\qquad
 Z_n'''=-4\kappa\big[(p^{-3/2})'C+2p^{-3/2} C'\big].             \tag{9}
$$
In particular $Z_n$ is algebraic, since $Z=(Q-P)/z$ equals
$$
             2WP^{3/2}+3zW^2P^2+4z^2W^3P^{5/2}+\cdots            \tag{10}
$$
and here all position and $P$ coefficients through $n$ are polynomial.

If $p$ is constant, $Z_0=2W_0$ is polynomial by (9). The cancellation lemma and $p=1$ contradict normalization.

If $p=L^2$ for a nonconstant affine $L$ with $L(0)=1$, write $C=c_0+c_1 L+c_2 L^2$. The right side of (9) is a nonzero constant factor times
$$
                   -3c_0 L^{-4}-c_1 L^{-3}+c_2 L^{-2}.
$$
A third derivative of a Puiseux series cannot have powers $-3,-2,-1$, since differentiating powers $0,1,2$ three times kills them. Hence $C$ is constant. Now $A=B=1$ and the remaining squares are affine by inertia. The rationality of $Z_0'''$ makes $Z_0$ rational. For example, subtract the normalized field trace to get a function with zero third derivative. Thus $W_0$ is rational as well, and its only possible nonconstant terms come from affine nonconstant squares and are in irrational square classes. They must cancel, so $W_0$ is constant. The lemma makes the leading positions constant. Therefore all $W_j$ through order $n$ are polynomials. If a first nonzero $W_j$ occurred before $n$, (10) would give $Z_j=2L^3W_j$, a polynomial of degree at least three, impossible by (9). Thus $Z_n=2L^3W_n$ is polynomial, contrary to the nonzero pole in (9).

### Nonsquare $p$

Let $R_n$ be the rational square-class component of $W_n$ over $\mathbb C(\tau)$. Only constant or square leading $s_e$ can contribute to this component, since the coefficients of the positions through $n$ are affine. Inverting the identity for $Q$ gives
$$
 W\sqrt P=\frac{1-(1+z Z/P)^{-1/2}}{z}.
$$
For $j<n$ the coefficient on the right is rational, by (9). Thus every $W_j$ for $j<n$ belongs to the square class of $p$ (or vanishes). At order $n$ the component of $Z_n$ in the square class of $p$ is exactly $2p^{3/2}R_n$. Indeed all coefficients at lower orders in the inverse formula are rational after multiplication by $\sqrt P$, and only $Z_n/(2p)$ contributes to this class on the right. This works also for $n=0$. Differentiation preserves each class, so
$$
                -(p^{3/2}R_n)'''=
                    2\kappa\big[(p^{-3/2})'C+2p^{-3/2}C'\big].    \tag{11}
$$
The rational function $R_n$ has no poles away from the zeros of $p$, and at those simple zeros can have at most a simple pole by comparing orders in (11).

For quadratic $p$, at infinity the right side of (11) is $O(\tau^{-2})$. Any nonzero polynomial part of $R_n$ would violate this. Hence $R_n=N/p$ for a polynomial $N$ of degree at most one. The third derivative of $N\sqrt p$ at infinity is $O(\tau^{-4})$ since its polynomial part has degree at most two. The right side would have nonzero leading order $\tau^{-2}$ or $\tau^{-3}$ for $C$ of degree two or one, respectively. Thus $C$ is constant. But $A=B=1$ makes all the remaining squares affine, so $R_n$ must be polynomial from its definition, hence zero. This contradicts (11).

For linear $p$, we show $C$ must be nonconstant affine.

* If $n=0$, $R_0$ is bounded at infinity, being a sum of constants and rational reciprocals of affine roots. A quadratic $C$ would give order $\tau^{-1/2}$ on the right of (11), whereas the left is $O(\tau^{-3/2})$. Constant $C$ forces all remaining squares affine, hence $R_0$ constant. This cannot give the pole of order $5/2$ required at $p=0$.
* If $n>0$, then $W_0$ has no rational part, since it lies in the class of $p$. There is at least one constant remaining square, since the nonzero constant $U$ must cancel in the rational part at infinity. Any group of varying squares outside the class of $p$ must cancel reciprocally. This includes nonconstant squares of affine polynomials by separation of their simple poles. Such a group has at least two members. If any square varies, $W_0$ cannot be constant by the cancellation lemma. Thus at least one varying group in the class of $p$ occurs. As at most three edges vary, a varying group outside that class could only be a pair, leaving one edge proportional to $p$. Inertia and the nonzero weighted square sum of that pair force its common polynomial to be affine. Hence all remaining squares are affine. The same conclusion holds if none varies. In particular $R_n$ is polynomial. A constant $C$ again contradicts (11) at the root of $p$.

Thus write $s=p'\ne0$, $C=c_0+c_1p$ with $c_1\ne0$, and $K=ks$. Since $A,B$ are affine with product of degree one, $k=\pm c_1$.

## The next forced derivative has a forbidden residue

Consider local Puiseux series in $p$ at $p=0$. We need $Z_{2n+1}$ to have such an expansion without logarithms. When $n=0$ the initial position coefficients through one are affine. The first-order equations for $P_1,Q_1$ have only half-integer powers on the right and give Puiseux series by integration. Thus (10) suffices. If $n>0$ all remaining leading squares are affine. The position coefficients through $2n+1$ follow by twice integrating the forces with factors $z^{n+3}$ for the two singular edges and $z^{n+6}$ for exterior terms. These forces at the needed orders use only earlier position and $P,Q$ coefficients through order at most $n$. They are analytic at $p=0$ or have only powers in $\frac12+\mathbb Z$ in their singular terms, since the leading squares are affine. Equations (2) similarly give $P_j,Q_j$ through $2n+1$ by three integrations with a factor $z^{n+1}$, again using only coefficients through $n$. No negative integer powers arise on the right of these integrations. Thus no logarithms occur. Formula (10) now proves the assertion about $Z_{2n+1}$.

Use (2) at the first nonpolynomial order $n+1$ of $P,Q$. After three integrations, their parts with powers in $\frac12+\mathbb Z$ are respectively
$$
 \begin{split}
 [P_{n+1}]_{1/2}&=\frac{\kappa}{s^2}
    \left[-8c_0p^{1/2}-\frac{16}{3}(\tfrac12 c_1+k)p^{3/2}\right],\\
 [Q_{n+1}]_{1/2}&=\frac{\kappa}{s^2}
    \left[8c_0p^{1/2}+\frac{16}{3}(\tfrac12 c_1-k)p^{3/2}\right].
 \end{split}
$$
The integer-power parts of the resulting $f=P^{-3/2}$ and $g=Q^{-3/2}$ combinations are
$$
 [(g+f)_{n+1}]_{\mathbb Z}=\frac{16\kappa k}{s^2p},\qquad
 [(g-f)_{n+1}]_{\mathbb Z}=\frac{\kappa}{s^2}
                  \left[-\frac{24c_0}{p^2}-\frac{8c_1}{p}\right].
$$
Indeed lower coefficients of $P,Q$ are polynomial, so all other Taylor contributions at this order carry the half-integer class.

Compare order $n+1$ in the difference equation (3) with $E=z^{-n}$. The left side is $-Z_{2n+1}'''$. In the right side
$$
        2\kappa\big[(g+f)'C+2(g+f)C'+(g-f)K\big]+O(z^2),
$$
the only possible negative integer powers are obtained from the two displays just above, with the leading $C,K$. In fact the $z^2$ self-interaction terms use coefficients only through $n-1$, which have the half-integer class after multiplication by the force. Exterior terms use coefficients only through $n-2$ and are regular or in the half-integer class since the remaining leading squares are affine when $n>0$. Substitution gives coefficient
$$
                          \frac{16\kappa^2 k c_1}{s}
$$
at $p^{-1}$. This is nonzero. No third derivative of a Puiseux series can have such a residue. The contradiction eliminates the last fast scale and proves the claim.
