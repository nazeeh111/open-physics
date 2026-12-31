# Disjoint pairs on a distance surface

Suppose a spatial positive-mass four-body constant-inertia orbit has signed distance closure of dimension two. At a generic point of any irreducible component of the hyperplane section at infinity, exactly two homogeneous lengths cannot vanish on disjoint pairs. Both vanishing physical lengths, two bounded nonzero lengths, and one bounded length paired with a weaker pole are included.

For arbitrary positive masses, use the common reduction through the paragraph introducing equation (3) and the [fast-scale proof](disjoint-fast.md) for the exceptional linear square. The latter uses equations (5)–(6) and their row calculation below. For the natural time scale, use the derivation through (9), then [the singularity proof](disjoint-natural.md). Two earlier, independent arguments with the extra assumption of three algebraically independent mass ratios are retained and marked below.

## Coordinates and rescaling

Use pairs $A=12,\ B=34$ and the notation of [the cycle argument](cycles.md), but **multiply all position vectors by the initial value of $z$**, a reciprocal maximal length. Keep the physical signed lengths $r=r_{12},s=r_{34}$ and write $l_{ij}=zr_{ij}$ for the four crossing lengths. Time is scaled by $h=z^\gamma$, so primes in this proof mean differentiation in $\tau=t/h$. Set
$$
 \begin{gathered}
 d_{ij}=w+\alpha_i u+\beta_j v,\qquad
 \alpha=(m_2,-m_1)/M_A,\quad \beta=(-m_4,m_3)/M_B,\\
 F=\sum_{\mathrm{cross}}\frac{w_{ij}}{l_{ij}},\quad
 \mu_A R_A=-\sum_{\mathrm{cross}}
             \frac{w_{ij}\alpha_i d_{ij}}{l_{ij}^3},\qquad
 \mu_B R_B=-\sum_{\mathrm{cross}}
             \frac{w_{ij}\beta_j d_{ij}}{l_{ij}^3}.
 \end{gathered}
$$
Here $w_{ij}=m_i m_j$, $M_A=m_1+m_2,\ \mu_A=w_{12}/M_A$, and similarly for $B$. The equations are
$$
 \begin{split}
   w_{12}/r+w_{34}/s&=U-zF,\\
   u''&=-h^2 M_Au/r^3+h^2 z^3 R_A,\qquad
   v''=-h^2 M_B v/s^3+h^2 z^3 R_B,\qquad w''=O(h^2 z^3),\\
   (r^2)'''&=2h^2 M_A (1/r)'+h^2 z\, T_A/\mu_A,\qquad
   (s^2)'''=2h^2 M_B (1/s)'+h^2 z\, T_B/\mu_B,\\
   T_A&=2\mu_A(u\cdot R_A)'+4\mu_A u'\cdot R_A,
 \end{split}                                                       \tag{1}
$$
with $T_B$ given by the corresponding expression for $v$. All products are bilinear.

Use the [divisorial time scaling](two-zeros.md) with one independent residue parameter, as in [the adjacent two-zero argument](surface-mixed-adjacent.md). Write $X=u_*\cdot w_*$, $Y=v_*\cdot w_*$, $R=u_*\cdot v_*$ for the initial leading pairings, where stars denote initial reductions. The three initial leading vectors are null by inertia. The projective coordinates $[X:Y:R]$ vary on an algebraic curve, since the four crossing squares are
$$
               2(\alpha_i X+\beta_j Y+\alpha_i\beta_j R)
$$
and the three coefficient arrays are independent. No two of $X,Y,R$ can vanish identically, so at a generic point all three vectors are nonzero and their span contains a nondegenerate plane. The bounded frame therefore exists, also when just one of $X,Y,R$ vanishes. All time derivatives of every quantity divided by its initial power of $z$ are bounded. The key time normalization is that if $\gamma>0$ at least one leading velocity is nonzero. We use the reduction of formal series in the rescaled time.

The physical lengths have one of three behaviors, after interchanging the pairs if needed.

1. Both are units.
2. $r$ is a unit and $s=z^{-\delta}L$ with $0<\delta<1$ and $L$ a unit.
3. $r=z^p R_1,\ s=z^p R_2$ with $p>0$ and both $R_i$ units.

The first two cases have natural time factor one. The third has natural factor $z^{3p/2}$ and $\gamma\ge3p/2$ by bounded normalized accelerations. Denote the ratio of $h$ to the natural factor by $k$.

## Faster scaling gives a contradiction

Suppose $k\to0$. The leading positions are affine lines. We show $F_0$ is polynomial in $\tau$. All coefficients of a fixed order discussed here are taken on the common discrete fractional lattice.

In case 1 the two leading physical squares are polynomials of degree at most two by (1). The potential requires constant positive $U$ as the weighted sum of their signed reciprocal square roots. Taking a branch to infinity shows both are constant. By induction the coefficients of both squares through order one are polynomial. Indeed the internal terms on the right in (1) have the strictly positive order factor $h^2$, and the exterior terms have order above one. The coefficient of $z$ in the potential gives the assertion.

In case 2 put $r_*=w_{12}/U$ and
$$
         J=(r^2-r_*^2)/z^\delta
           =z^{-\delta}r_*^2
                   [(1-(w_{34}z^\delta/L+zF)/U)^{-2}-1].
$$
Both $L_0^2$ and $J_0=2r_*^2 w_{34}/(U L_0)$ are polynomials of degree at most two by (1), hence constant. The equations for $L^2$ and $J$ through order $1-\delta$ have polynomial coefficients by induction. In the equation for $J$ eliminate $1/r$ by the potential. The terms with $F,T_A$ first enter above $1-\delta$ because of the positive order factor $h^2$. The displayed expression for $J$ gives polynomial $F_0$.

In case 3 write $P=R_1^2$, $\rho=w_{34}/w_{12}$, $Q=R_2^2/\rho^2$. Then
$$
 \begin{split}
 Q&=P/(1-z^p(U-zF)\sqrt P/w_{12})^2,\\
 P'''&=2k^2 M_A (1/\sqrt P)' + k^2 z^{p+1} T_A/\mu_A,\\
 Q'''&=-2k^2 (M_B/\rho^3)(1/\sqrt Q)' + k^2 z^{p+1} T_B/(\rho^2\mu_B).
 \end{split}                                                      \tag{2}
$$
The roots use $\sqrt P=R_1$ and $\sqrt Q=-R_2/\rho$. Here $P_0=Q_0$ is polynomial of degree at most two. Subtract the last two equations, comparing $k^2$ with $z^p$. If $k^2$ has smaller order, $(1/\sqrt{P_0})'=0$. For larger order $(P_0^{3/2})'''=0$, also forcing constancy. For equal orders and nonconstant $P_0$, direct differentiation and cancellation of $P_0'$ gives
$$
             6P_0 P_0''-(P_0')^2=\text{nonzero constant}.
$$
Thus $P_0$ could be nonconstant linear in this exceptional case. But here $k^2=z^p$ implies $\gamma=2p$. A separate argument for that possibility follows below.

When $P_0$ is constant, all $P,Q$ coefficients through $p+1$ are polynomial by induction in (2). The identity
$$
       (U-zF)/w_{12}=z^{-p}(1/\sqrt P-1/\sqrt Q)
$$
then gives polynomial $F_0$ by comparing coefficients.

When $P_0$ is linear and $\gamma=2p$, the leading positions are again affine lines preserving the three null directions. Write them as $A u_*, B v_*, D w_*$ with $A,B,D$ affine and initially one. We analyze this case below using continuation away from the single root of $P_0$.

### What polynomiality implies

Whenever $F_0$ is polynomial, it is constant since every branch is bounded near infinity. Group varying crossing squares by equality after normalization to value one at zero. The reciprocal sum in each varying group vanishes at zero by separation of square classes and of simple poles of rational reciprocals. Thus each group has at least two members. A varying pair has nonzero weighted square sum at zero, by its negative real length ratio. With four edges, a single varying pair or triple is impossible by the vanishing weighted sum of the normalized squares. Two varying pairs require two independent length ratios and hence give only finitely many projective points by the same nonzero weighted sums. Thus either all four squares are constant or they vary proportionally.

In either case the derivative of every ratio on the projective infinity curve vanishes at the initial point. This means the derivation induced by $h\delta$ on the residue field is zero, since one of those ratios is a transcendence basis. Put $\sigma=(h\delta z/z)_0$. The leading acceleration matrix is now $(S-\sigma)(S-(1+\gamma)\sigma)$ with $S$ skew, just as in the curve argument, because the residue derivation is zero. All leading accelerations vanish. This matrix cannot annihilate a nondegenerate plane unless $\sigma=0$ and $S=0$, by the elementary skew argument of [curve-two.md](curve-two.md). That would contradict the time normalization since $\gamma>0$.

### The exceptional linear square

Return to (2) with $k^2=z^p$ and $P_0=q$ a nonconstant linear polynomial. All coefficients of $P,Q$ through $p+1$ and of the normalized positions through order one continue holomorphically along every finite path avoiding the single root of $q$. For the position coefficients this follows by integration of the equations, whose inner terms have the positive factor $k^2$ and exterior terms are above the stated order. Equations (2) have the same property. Thus $F_0$ continues holomorphically there by the potential identity.

A nonconstant crossing square whose root is away from the root of $q$ must belong to a reciprocally cancelling group. Indeed half-integer singular terms at such a point must cancel identically as germs, by separating from the integer terms. Further separation by square classes groups proportional nonsquare polynomials. For double roots the rational simple poles also group only proportional polynomials. Any other varying normalized square must therefore equal $q/q(0)$ or its square. We treat these possibilities below.

The three affine factors $A,B,D$ have initial value one. The four normalized crossing squares are
$$
     s_{ij}=2(\alpha_i X AD+\beta_j Y BD+\alpha_i\beta_j R AB).
                                                                   \tag{3}
$$
**Alternative grouping argument for algebraically independent mass ratios.** They cannot be proportional as functions of time, by the zero residue-derivation argument above. Nor can there be a cancelling varying group. A three-member such group would force all four proportional by inertia. A pair would require a proportionality $s_{ij}=\kappa s_{kl}$ with $\kappa=(w_{ij}/w_{kl})^2$. Subtracting the two expressions in (3) gives a relation among $X/B,\ Y/A,\ R/D$ with three nonzero coefficients. This is because the individual differences $\alpha_i-\kappa\alpha_k,\ \beta_j-\kappa\beta_l,\ \alpha_i\beta_j-\kappa\alpha_k\beta_l$ are nonzero at generic masses. If one initial pairing vanishes, the relation would fix the other two up to scale, impossible on a projective curve. If none vanishes, reciprocity of the affine linear functions at their roots forces $A=B=D$, again impossible. More explicitly distinct nonconstant normalized affine polynomials have distinct zeros. The rational reciprocals from each distinct group must separately cancel, including a possible constant group. With three nonzero coefficients only one group is possible.

Thus the four squares separate into exactly two groups of two proportional squares, with each group having zero weighted sum of its squares. This follows by the independence of $1,q,q^2$ and the inertia equation. A diagonal grouping is impossible by precisely the same argument as for a cancelling pair, now with $\kappa=-w_{ij}/w_{kl}$. For opposite corners the three differences are still nonzero, since vanishing of the first or second requires, respectively, $m_k^2m_l=m_i^2m_j$ or $m_l^2m_k=m_j^2m_i$, proper algebraic relations excluded by the mass hypothesis. For the third, the products of offsets have the same sign while $\kappa$ is negative. Hence the groups are the rows or columns. Interchange $A,B$ and the physical binaries if necessary so they are rows. Their zero sums imply $X=0$. Therefore $Y,R$ are nonzero, $u_*,w_*$ are parallel, and
$$
                       s_{ij}=2\beta_j B (Y D+\alpha_i R A).        \tag{4}
$$
The two entries of a row have opposite real ratio. Their weighted reciprocals cannot cancel. Each row has normalized polynomial one of $1,q/q(0),q^2/q(0)^2$, with different rows having different polynomials.

### A two-order test at the exceptional linear square

We give details because the linear square itself satisfies the leading scalar equations. Put $\epsilon=z^p,\ x=\sqrt P,\ \theta=\tau$ and use $P$ as the independent variable, by formal inversion around $\tau=0$. This is possible because $P_0=q$ has nonzero constant derivative $c$. Below a subscript on a function denotes a coefficient of $z$ in this new coordinate. Let $a=M_A,\ b=M_B/\rho^3,\ W=(U-zF)/w_{12}$. Equation (2) gives
$$
 \begin{split}
 \mathcal B&=(Q-P)/\epsilon
             =2W x^3+3\epsilon W^2 x^4+\cdots,\\
 \mathcal B'''/P'&=-2(a+b)(1/x)'/P'+2\epsilon b W'/P'
       +\epsilon z\left(\frac{T_B}{\rho^2\mu_B}
                              -\frac{T_A}{\mu_A}\right)/P'.        \tag{5}
 \end{split}
$$
The primes are still derivatives in $\tau$. For a function of $P$, use
$$
 \frac{\mathcal B'''}{P'}
   =\mathcal B_{PPP}(P')^2+3\mathcal B_{PP}P''
                             +\mathcal B_P P'''/P' .
$$
Through order $1+p$ one has
$$
   P''=2\epsilon a/x+C(z),\quad
   (P')^2=8\epsilon a x+2C(z)x^2+D_1(z),\quad
   P'''/P'=-\epsilon a/x^3,                                      \tag{6}
$$
by (2), since exterior terms first appear at $1+2p$. Here $C,D_1$ are constant with respect to $P$, with $C_0=0$ and $(D_1)_0=c^2$. The coefficients can be read as Laurent expansions at $x=0$ by continuation of the germs. The explicit order comparison below needs only the initial two layers of (1), so there are no hidden logarithms.

At order one in (5) an $x^{-5}$ term can come only from a term proportional to $x$ in $-2 F_0 x^3/w_{12}$. Indeed the terms with no exterior $F$ are multiples of powers $x^{3+j}$ with $j\ge0$. Their third derivatives with the factors in (6) contribute no $x^{-5}$. The right side has no such term either. A row with normalized polynomial $q^2/q(0)^2$ would give just this nonzero term, since its two reciprocal coefficients do not cancel. We have therefore reduced to the two row polynomials $1,q/q(0)$. By their common factor $B$ in (4), $B=1$. At $P=0$ in the leading positions the varying row, say $i$, has $w_0+\alpha_i u_0=0$, so $d_{ij,0}=\beta_j v_*$ there. The leading $u_0$ cannot vanish there, since $A,D$ cannot share a zero with the other row constant.

Write $s_{ij}=t_j x^2$ in the varying row and put
$$
      G=-\sum_j\frac{w_{ij}\alpha_i\,u_0(0)\cdot d_{ij,0}(0)}
                              {t_j^{3/2}},
$$
where zero arguments denote $P=0$ and the roots have their inherited signs. The factors $t_j$ have ratio $\beta_3/\beta_4<0$, so the two terms cannot cancel. This is the coefficient of $x^{-3}$ in the leading $\mu_A u\cdot R_A$. The leading $\mu_B v\cdot R_B$ has no such term because $v_*^2=0$. Consequently the coefficient at $z^{1+p}x^{-5}$ on the right in (5) is $3G/\mu_A$. The $2\epsilon b W'/P'$ term only has a pole of order at most three in this comparison.

On the left, position coefficients before order $p$ are polynomials in $P$ by (1) and the change of variable (6). At order $p$ the terms linear in $x$ of $u,v,w$ are
$$
            4a u_0(0)x/c^2,\qquad -4b v_0(0)x/c^2,\qquad 0.
$$
Indeed their second derivatives in $\tau$ come from $-a u_0/x^3,\ b v_0/x^3,0$ by (1), and the leading $x''$ is $-c^2/(4x^3)$. The change to the coordinate $P$ contributes no extra linear term in $x$, since the order-$p$ contribution of $P''$ in (6) has pole order only one in $x$. All other parts at these orders are polynomials in $P$ or higher nonnegative powers of $x$. It follows that the coefficient of $x^{-2}$ in $F_p$ is $4a G/c^2$. Indeed only the first variation of the varying row contributes such an even negative power. All products of earlier polynomial variations of the squares carry odd powers of $x$, because the leading reciprocal is proportional to $x^{-1}$.

For clarity, terms of $\mathcal B$ containing $F$ before order $1+p$ carry only even powers from the varying row, or odd powers at least three from the constant row, by the factor $x^3$ in (5). When differentiated three times with the order-zero terms of (6), or with the polynomial-in-$P$ factors involving $C,D_1$, these cannot contribute $x^{-5}$. Terms multiplied by the explicit $\epsilon$ in (6) use at most $F_0$ and cannot reach order $-5$ either. The term $3\epsilon W^2 x^4$ involving $F_0$ has powers at least three. Thus the coefficient at $z^{1+p}x^{-5}$ on the left comes solely from the term $-8a G x/(w_{12}c^2)$ of $\mathcal B$. Multiplying its third $P$-derivative by $c^2$ gives $-3aG/w_{12}=-3G/\mu_A$, the opposite of the required coefficient. This excludes the last faster scale.

## Natural scales

Let $k=1$. The leading two non-weak binary lengths are constants. In case 3 this follows at once from (2), since the coefficients of $(1/\sqrt P)'$ have opposite real signs and $P_0=Q_0$. In case 1 the two radial equations in (1) give first integrals. For example $x=1/r_0$ satisfies
$$
           (x')^2=2M_A x^5+c_1 x^4+c_2 x^6 .
$$
Indeed one integrates $(r_0^2)''=2M_A/r_0+c$ after multiplication by $(r_0^2)'$. The reciprocal of the other binary has the analogous form and is affine in $x$ with nonzero constant term by the potential. A nonconstant $x$ would give a polynomial identity of degree at most six with two different roots each of multiplicity at least four, impossible because the coefficient of $x^5$ is nonzero. In case 2 the leading $r$ is fixed, $(L_0^2)'''=0$ and $J_0$ is a nonzero constant times $1/L_0$. The equation for $J_0$ is $J_0'''$ equal to a constant times $J_0'$. Thus $1/L_0$ is entire, forcing $L_0$ constant as well.

The limiting positions in all three cases have the form
$$
               u_0=A u_*,\qquad v_0=B v_*,\qquad w_0=D w_* ,
$$
with $D$ affine and $A''=-a A,\ B''=-b B$. Here $a\ne0$, and $b=0$ precisely for the weak pole. These assertions follow from (1), because each limiting vector has identically zero square and its acceleration is proportional to itself. Its initial value and derivative are then mutually orthogonal null vectors and hence proportional in three dimensions. Initially $A=B=D=1$. Put $\partial=d/d\tau$. For $b\ne0$ write
$$
    A=a_+ e^{\lambda\tau}+a_- e^{-\lambda\tau},\qquad
    B=b_+ e^{\xi\tau}+b_- e^{-\xi\tau},
        \qquad \lambda^2=-a,\quad \xi^2=-b.
$$
Let $\mathcal K$ be the rational function field generated by $\tau$ and these exponentials. If $\xi/\lambda$ is rational use a primitive common exponential, denoted $y$, so $A,B$ have coprime positive frequency indices $n,m$. Otherwise use the two independent exponentials. For the weak pole use just $y=e^{\lambda\tau}$. These are algebraically independent variables over $\mathbb C(\tau)$ in the indicated cases by linear independence of exponentials of distinct exponents over the polynomials, which follows by annihilating all but one by constant-coefficient differential operators. When working with a generic residue parameter, all comparisons can be made after embedding the finite set of initial coefficients in the complex numbers together with their generated field over the rationals. The constants of the formal series belong to that field or an algebraic extension.

The four observer squares are (3). Their square roots generate a multiquadratic extension of $\mathcal K$. Separate identities by square class over $\mathcal K$, noting that differentiation preserves each class. Put $F_0=\sum w_{ij}/\sqrt{s_{ij}}$ with the prescribed roots. The following three identities are necessary, in their respective cases.

* In case 1 let $L_a=\partial^2+a,\ L_b=\partial^2+b$. For $a\ne b$ one has
$$
     2\partial L_a L_b F_0
      =a L_b T_{A,0}+b L_a T_{B,0}+E ,                           \tag{7}
$$
and for $a=b$ one has
$$
     2\partial L_a F_0=a(T_{A,0}+T_{B,0})+E.                      \tag{8}
$$
Here and subsequently $E$ is an exponential polynomial in the indicated variables, regular at all finite $\tau$ and nonzero exponential coordinates. Indeed every inner square coefficient of order below one is such a polynomial, by the internal radial equations and constant leading values. Each coefficient solves a linear equation with constant coefficients and forcing built from earlier coefficients, with modes $0,\pm\lambda$ or $0,\pm\xi$. At order one, putting $P_1=\mu_A[r^2]_1$, $Q_1=\mu_B[s^2]_1$, one has
$$
       \partial L_a P_1=T_{A,0}+E_1,\quad
       \partial L_b Q_1=T_{B,0}+E_2,\quad
                   aP_1+bQ_1=2F_0+E_3.
$$
These give (7)–(8).
* In case 2, at order $1-\delta$ in the equation for $J$, one obtains
$$
                    2\partial L_a F_0=a T_{A,0}+E .               \tag{9}
$$
The coefficients of $L^2$ through this order are polynomials by (1), since its internal force is multiplied by $z^{3\delta}$ and its external force by $z^{1+2\delta}$. The identity follows by substituting the potential expression for $J$ and $1/r$.
* In case 3 the same identities (7) apply after replacing the two radii by $R_1,R_2$ and taking order $p+1$. Indeed, at $k=1$, the radial equation for $R_1^2$ has coefficient $M_A/R_{1,0}^3=a$ and forcing $z^{p+1}T_A/\mu_A$, likewise for $B$. The potential becomes
$$
             w_{12}/R_1+w_{34}/R_2=z^p U-z^{p+1} F .
$$
All earlier square coefficients are exponential polynomials. Here $a/b$ is negative real, so the two frequencies are incommensurate.

The identities imply a useful simple-root test. An irreducible divisor where a crossing square has a simple zero contributes a pole of order $11/2$ to the left of (7), or $7/2$ to the left of (8)–(9). The right side has maximum orders $9/2$ and $5/2$, respectively, from those same terms. This follows by differentiating $s^{-1/2}$ on the left and at most three times or once on $s^{-3/2}$ on the right. Thus the simple-zero contributions must cancel at leading order. Terms from double zeros have integer powers and cannot affect this test. The derivation is transverse at the generic point of each divisor in the polynomial and Laurent variables. For if its defining irreducible polynomial divides its derivative, the quotient is constant by the degree in $\tau$ and the ranges of the Laurent exponents. The coefficients of different exponential monomials then satisfy $f'=(\text{constant})f$, forcing just one monomial and constant coefficient by the independence of exponents. This is a unit. This argument also applies when the center factor $D$ is nonconstant.

The [natural-scale argument](disjoint-natural.md) now applies for arbitrary positive masses. The remaining sections below give a separate argument at algebraically independent mass ratios.

### The weak-pole case

Here $B,D$ are affine. If $Y\ne0$, the zeros of (3), for fixed generic $\tau$ and variable $y$, are the targets
$$
         A=-\frac{\beta_j Y BD}{\alpha_i(XD+\beta_j RB)}
$$
whenever the denominator is nonzero. If $X\ne0$, the two column values before division by $\alpha_i$ are distinct whenever finite. If one is identically infinite, the other gives two distinct nonzero targets. For two finite columns, at most one pair of targets can coincide, since the two $\alpha_i$ are opposite in sign with unequal magnitudes. Thus there are either four unique targets or at least two unique targets whose ratio is not $-1$. In the two-column case with one shared target that ratio is $(\alpha_1/\alpha_2)^{\pm2}$. The Laurent expression $A=a_+y+a_-/y$ has at most two nonzero critical values, which are opposites. At least one unique target therefore gives a nonshared simple root. If $X=0$, the two targets are independent of the column and again have ratio different from $-1$. The two terms within either row have opposite real square ratio and cannot cancel. This too violates (9).

If $Y=0$, both $X,R$ are nonzero. The crossing squares are $2\alpha_i A(XD+\beta_j RB)$. A nonconstant affine column factor gives a simple zero not shared by the other column, unless the affine factors are proportional. Within the column the two terms cannot cancel, by the opposite real row ratio. If the two factors are proportional, then $D=B$. This also includes the case when both factors are constant. All squares are then proportional to $AB$. Their reciprocal sum is nonzero at the initial point. Indeed on the line $Y=0$ the ratio $X/R$ varies generically, and the two distinct column linear forms have separate zero loci, each with uncancelled row pair. Thus a simple zero of $B$ or of $A$ in the torus already gives the contradiction. Otherwise $A$ is a single exponential and $B=D=1$. Each square is a constant times $A$. In the nonsquare class of $A$, $F_0$ is a nonzero multiple of $A^{-1/2}$ and $T_{A,0}=-3\lambda F_0/2$ with the growing sign chosen so $A=e^{\lambda\tau}$. Substitution violates (9), since its left coefficient is $3\lambda^3/4$ and its right coefficient is $3\lambda^3/2$.

### The two oscillating binaries with one vanishing pairing

Let $a,b\ne0$. First take $R=0$, so $X,Y$ are nonzero. In (3) the zeros, ignoring the affine center factor, are the four distinct nonzero targets
$$
                        A/B=-\beta_j Y/(\alpha_i X).
$$
Distinctness uses generic masses. For incommensurate frequencies the two independent exponential variables give simple unshared divisors at these targets. For instance one can take the second variable generic and solve for the first, avoiding all critical values. For commensurate frequencies with nonconstant ratio $A/B$, view that ratio as a rational function in $y$. At least one of the targets has a simple preimage in the torus where $A,B$ are nonzero. To verify this, a rational map of degree $N$ has total ramification $2N-2$. Four nonzero finite targets with no usable simple preimage would require ramification at least $(4N-2)/2$ if at most two simple preimages in total are exceptional. This bound follows by charging at least half the multiplicity for each preimage of multiplicity at least two. When $n\ne m$, zero and infinity are not over the targets, and the number of common roots of $A,B$ in the torus is at most two since $\gcd(n,m)=1$. When $n=m=1$ the two functions either are proportional or have no common root in the torus, leaving only zero and infinity as exceptions. Hence the required simple root exists. The common center factor does not vanish identically on this divisor because $\tau$ is independent of $y$.

When $A/B$ is constant we have $A=B$ and equal frequencies. The common square factor is $AD$. The reciprocal sum is nonzero at the initial point since $X/Y$ varies on the line $R=0$ with four distinct zero loci. Simple zeros of $A$ or $D$ give the contradiction. In their absence $D=1$ and $A$ is a single exponential. Then (8) is contradicted by the same coefficient ratio as after (9), using $T_{A,0}+T_{B,0}$.

For $X=0$ or $Y=0$ interchange the binaries if needed and take $X=0$. The squares are proportional within each row and have the form (4). At least one of the two targets $A=-YD/(\alpha_i R)$ has a simple preimage, since their ratio is not $-1$. For a constant $D$ this uses simple noncritical roots of the Laurent expression $A$, also for a higher positive index. For nonconstant $D$ the targets vary with the independent time coordinate. If $B$ is nonzero on the selected divisor, that row gives two simple-root contributions which cannot cancel. If $B$ also vanishes there, the selected row has double zeros but the other row has simple zeros, again with noncancelling reciprocals. The half-integer pole test still applies.

### The two oscillating binaries with three nonzero pairings

Here $X,Y,R$ are all nonzero. The leading positions for every local value of $\tau$ project onto the same projective curve of crossing squares because the defining homogeneous equations of the surface hold along the rescaled motion. In the coordinates of (3) this projection is $[XAD:YBD:RAB]$. In particular $A/D$ and $B/D$ are algebraically dependent. The independent exponential variables make this impossible if the frequencies are incommensurate. For commensurate frequencies with $D$ nonconstant, $A/B$ must be constant. Otherwise $A/B$ recovers $y$ up to finite ambiguity while $A/D$ supplies the independent time variable. Thus we need only the case of one exponential variable $y=e^{\lambda_0\tau}$, with $D$ constant or else $A=B$.

At least one of the four functions $s_{ij}$ is nonsquare in $\mathcal K$. For $D$ nonconstant, $A=B$ and the term $2(\alpha_i X+\beta_jY)AD$ gives a simple root in $\tau$ for any pair with nonzero parenthesis. Suppose $D=1$ and write $A=a_+ y^n+a_- y^{-n}$ and $B=b_+ y^m+b_- y^{-m}$ with $\gcd(n,m)=1$.

If either function is a monomial, the orders at zero and infinity give a nonsquare. In detail two oppositely growing monomials give orders $-n,-m$ in some order, and both cannot be even. If one is a monomial and the other has both terms, the two pole orders are $n+m$ and the index of the two-term function. If both monomials grow at the same end, the pole there has order $n+m$, and the opposite zero has order $\min(n,m)$ unless $n=m$. In the latter case $n=m=1$ and at least one pair has noncancelled linear term there.

If both functions have two terms, a square at both ends requires $n+m$ even, so both indices are odd. Suppose $n\ge m$. In the square root of (3), compare the coefficient at $y^{(n+m)/2-n}$ from the two ends. At infinity, after factoring out $\sqrt{2\alpha_i\beta_j R a_+ b_+}\,y^{(n+m)/2}$, the coefficient at $y^{-n}$ has form
$$
                         C/\alpha_i+K_j,\qquad C\ne0.
$$
For $n>m$ this follows by expanding the square root of the leading product plus the ratios $X/(\beta_j R B)$ and $Y/(\alpha_i R A)$. At zero, after removing $\sqrt{2\alpha_i\beta_j R a_- b_-}\,y^{-(n+m)/2}$, the coefficient at $y^m$ has form $D_1/\beta_j,\ D_1\ne0$. If all four expressions were squares, equality of the squared coefficients for the two rows would force $K_j=-C(1/\alpha_1+1/\alpha_2)/2$ in both columns. Then equality of the column magnitudes would require $\beta_3^2=\beta_4^2$, impossible.

For $n=m=1$, compare the square of the constant term of a Laurent square root at the two ends instead. This requires for all $i,j$
$$
 \alpha_i^2 X^2(a_+/b_+-a_-/b_-)
       +\beta_j^2 Y^2(b_+/a_+-b_-/a_-)=0 .
$$
Thus $A=B$, but then the squares contain a single factor $A$ at its simple zeros for any pair with $\alpha_iX+\beta_jY\ne0$. This proves the nonsquare assertion.

Project (7) or (8) onto the square class of such a nonsquare. Its right-side error $E$ disappears. If both $A$ and $B$ grow at one end, invert $y$ if necessary so this end is infinity. The factors $D$ are fixed as functions of the independent time coordinate. Put $t=(n+m)/2$. The projected $F_0$ has nonzero leading term $C_* y^{-t}$. Indeed the dominant square on every edge is $2\alpha_i\beta_j R a_+ b_+ y^{n+m}$. No nonempty subset of their weighted reciprocal coefficients can cancel at the generic masses. After a common scaling their magnitudes are products of the row and column factors $m_i/\sqrt{|\alpha_i|},\,m_j/\sqrt{|\beta_j|}$, with ratios equal to the corresponding mass ratios raised to power $3/2$. Terms on the two diagonals have perpendicular phases, and equality within a diagonal would impose a mass product equality. This is independent of the initial root choices. The projected $T_{A,0}, T_{B,0}$ have respective leading coefficients $\lambda_0(t-2n) C_*,\ \lambda_0(t-2m) C_*$ at that same order. This follows directly from the two products in (1), each leading contraction $\mu_i u_i\cdot R_i$ being $-F_0/2$ at this end.

When $n\ne m$, (7) would therefore require
$$
 -2t(t^2-n^2)(t^2-m^2)
     +n^2(t-2n)(t^2-m^2)+m^2(t-2m)(t^2-n^2)=0 .
$$
The left side is $-3(n-m)^2(n+m)^3/16$, nonzero. When $n=m$, (8) gives zero on the left and a nonzero coefficient on the right.

Finally if there is no common growing end, $A,B$ are opposite monomials and $D=1$. At the end where $A$ grows, the dominant squares are $2\alpha_i X a_+ y^n$. Again no nonempty subset can cancel, since the two rows have perpendicular phases and the two masses within a row are distinct. Now $t=n/2$ and the $B$ contribution is of strictly smaller order. For unequal indices the same equation without the last summand reduces to $-3n^3(n-2m)(n+2m)/16=0$. At the opposite end it would require $m=2n$ as well. Equal indices contradict (8) by the factor-two discrepancy already noted after (9). This eliminates every natural-scale case and proves the proposition.
