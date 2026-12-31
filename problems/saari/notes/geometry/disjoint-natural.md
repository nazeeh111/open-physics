# Natural motion with disjoint homogeneous zeros

This argument uses the three alternatives and the derivation of equations (7)–(9) in [the disjoint-pair calculation](surface-disjoint.md). It removes the generic mass hypothesis at those scales. Use complex bilinear products and retain the signs of the square roots. A prime denotes the scaled time derivative.

## The four moving squares

Write $P=\alpha_i A u_*,\ Q=\beta_j B v_*,\ W=D w_*$ for one corner of the two-by-two array. Here $D$ is affine and $A''=-a A,\ B''=-b B$, with $a\ne0$. The case $b=0$ is a weaker pole, in which $B$ is affine. All three multipliers are one initially. Put
$$
 \begin{split}
 d&=P+Q+W,\qquad x=P\cdot W=\alpha_i X AD,\qquad y=Q\cdot W=\beta_j Y BD,\\
 r&=P\cdot Q=\alpha_i\beta_j R AB,\qquad s=d^2=2(x+y+r).
 \end{split}
$$
The three vectors are null and at least two of $X,Y,R$ are nonzero. For a single corner suppress its positive weight and write
$$
    F=s^{-1/2},\quad T_A=-2(P\cdot d\,F^3)'-4P'\cdot d\,F^3,\quad
                     T_B=-2(Q\cdot d\,F^3)'-4Q'\cdot d\,F^3.
$$
Each term is to be summed with weight $m_i m_j$. With $\partial=d/d\tau$ the total of
$$
  \mathcal L=2\partial(\partial^2+a)(\partial^2+b)F
      -(\partial^2+b)aT_A-(\partial^2+a)bT_B                       \tag{11}
$$
must be regular in the polynomial time and nonzero exponential variables of the linked proof. For $a=b$ or $b=0$ we also have the stronger third-order equations (8) or (9). Thus the fifth-order identity holds in all cases, by applying the extra constant-coefficient operator to a third-order identity if necessary.

A zero below is taken at the generic point of a divisor in these independent variables. The derivation is transverse by the exponential-polynomial argument after (9). We can use a local time parameter $\xi$ with derivative one along a transverse flow line. For one exponential variable this amounts to taking a local logarithm. The regular terms cannot cancel a negative or fractional leading power. In particular an isolated simple zero of a single crossing square gives an uncancelled term of order $-11/2$ in (11). The largest pole from the force side is of order $9/2$.

## Double and higher zeros with three nonzero products

For now take $D=1$ and a point with $xyr\ne0$ and $a b\ne0$. Put $p=A'/A,\ q=B'/B$ at the point. At a multiple zero
$$
    r=-x-y,\qquad yp+xq=0,\qquad
    d''\cdot d=ay+bx=:T,\qquad d'^2=2pq r .
$$
If $s=S\xi^2+\cdots$ has a double zero, its most singular coefficient in (11) vanishes only if $T=2S$. Indeed the left term contributes $-240/\sqrt S$ and the two subtracted force terms together contribute $120T/S^{3/2}$ including their minus signs. Since $S=T+d'^2$, this condition excludes $p=q=0$.

We show that even when $T=2S$ a single double zero cannot satisfy (11). Define
$$
  L=a P\cdot d+b Q\cdot d=-d''\cdot d,\qquad
  Z=a P'\cdot d+b Q'\cdot d=-d'''\cdot d.
$$
The order $-5$ condition is $d'''\cdot d+2d''\cdot d'=0$. To check it put $s=S\xi^2(1+u\xi+\cdots)$. The coefficient of order $-3$ in $aT_A+bT_B$ is $4(L'-3uL/2-Z)/S^{3/2}$, and $3uS=d'''\cdot d+3d''\cdot d'$. There is no term of order $-5$ from $F$ itself. Put $t=x/y\ne0,-1$. Substituting $p=-tq$ gives
$$
      a+bt+4t(1+t)q^2=0,\qquad 2a+(a-b)t-2bt^2=0 .
$$
Use time units with $q=1$ and divide dot products by the value of $y$ at the point. Then
$$
       a=-4t(1+2t)/3,\qquad b=-4(2+t)/3,\qquad S=-2t(1+t).
$$
In (11) multiply the coefficients at powers $-4,-3$ by $S^{3/2}$. They are respectively
$$
 \frac89 t(t+1)(85t^2-8t+85),\qquad
 \frac{32}{81}t(t-1)(t+1)(13t^2+136t+13).
$$
The remaining factors have no common root. [The coefficient check](check_disjoint.py) obtains them by expanding the two oscillators at the zero. Thus a lone double zero is impossible.

For multiplicity $k\ge3$, if $T\ne0$ the twice differentiated $-2(L F^3)'$ has pole order $3k/2+3$, strictly larger than any competitor from this edge. In the other case $S=0=T$ implies $p=q=0$. Then $t=-a/b$, $a\ne b$. The two oscillators are even about the point. Direct expansion gives
$$
    s=\tfrac5{12}ab r\,\xi^4+\cdots,\quad
    L=-\tfrac12 ab r\,\xi^2+\cdots,\quad Z=ab r\,\xi+\cdots,
$$
where $r$ on the right denotes its nonzero value at the zero. The leading coefficients in $2F'''$ and $aT_A+bT_B$ would require $48(5ab r/12)=8ab r$, impossible. Taking two more derivatives preserves the mismatch.

## Both oscillators with $X Y R\ne0$

The path of projective ratios $[XAD:YBD:RAB]$ lies on the given curve. Indeed all homogeneous polynomial identities of that curve hold in the leading motion by valuation and irreducibility at the generic initial point. Thus $D/B,D/A$ are algebraically dependent. If $D$ is nonconstant, it is algebraically independent of the exponential variables. Homogeneous grouping by powers of $D$ forces $A/B$ constant, hence $A=B$. The crossing squares divided by $2\alpha_i\beta_j A$ are
$$
                     R A+(X/\beta_j+Y/\alpha_i)D .
$$
The four coefficients of $D$ form an additive rectangle with two nonzero increments. At least one nonzero value occurs just once. Its simple zero as a linear expression in the independent $D$ is unshared. Thus $D=1$. Now $A,B$ have commensurable frequencies since two independent exponentials would give two algebraically independent ratios. Write the oscillators as Laurent binomials in a common nonzero variable $\eta$, with positive coprime frequency indices. Either binomial may have one term.

**Away from zeros of $A B$.** Any simultaneous zero must be at opposite corners, since dividing by $2\alpha_i\beta_j AB$ gives $R+X/(\beta_j B)+Y/(\alpha_i A)$. No row or column shares a zero. For opposite corners set $\alpha_k=-u\alpha_i,\ \beta_l=-v\beta_j,\ u,v>0$. At a simultaneous zero the two values of $x/y$ are
$$
           -\frac{v(1+u)}{u(1+v)},\qquad -\frac{1+u}{1+v}.
$$
They differ because equality would give $t=-1$. A zero of multiplicity at least two at both corners therefore requires $p=q=0$. At most one then has $T=0$, so a fourth-order zero would face only a double zero and its leading mismatch persists. If just one order is at least three, its leading singularity dominates the other. A simple zero and a double zero cannot coexist because the simple one contributes a half-integer pole while the double one gives only integer powers. The isolated-zero tests above now imply that every zero occurs on its diagonal partner with equal multiplicity.

**At zeros of $A B$.** A zero of just one oscillator cannot be a zero of a crossing square. At a common zero both oscillators vanish simply. The slopes of $s/2$ are $\alpha_i X A'+\beta_j Y B'$. Each corner with zero slope has a double zero from $r$ and contributes to (11) at order $-6$ only through the fifth derivative of $F$ since $P=Q=0$ there. For cancellation we need two such corners, necessarily opposite. Then $\alpha_k/\alpha_i=\beta_l/\beta_j=-u<0$, the ratio of their second-order square coefficients is $u^2$ in the order $kl$ to $ij$, and $w_{ij}/w_{kl}=u^2$. Cancellation of the inverse roots forces $u=1$. The other two corners then have opposite nonzero slopes, whose inverse square roots have nonzero imaginary ratio. Their half-integer poles cannot cancel. Hence only four simple zeros can occur at a common zero.

**The resulting Laurent identities.** The quotient of the two squares on either diagonal has no zeros or poles on the multiplicative line and is a monomial. If $A,B$ are both binomials with two terms, their product supplies both extreme exponents in each square. If just one is a monomial, the extremes are supplied by the product at one end and by the two-term oscillator at the other. If both are monomials with different exponents, each extreme is again unique. In every such case the extreme exponents are corner-independent and the quotient is constant.

Proportionality on even one diagonal gives a relation $c_0+c_1/A+c_2/B=0$. If $A/B$ varies this is impossible. Indeed a nontrivial relation would have all coefficients nonzero and would factor to $(A+d)(B+e)=de$ with $de\ne0$. Both factors would have to be Laurent units, impossible since neither oscillator has a constant term. When $A=B$, including the case of two identical monomials, each square is a nonzero constant times
$$
               A\,[R A+X/\beta_j+Y/\alpha_i].
$$
In the identical monomial case the quotient can be a monomial only if the two displayed constants $X/\beta_j+Y/\alpha_i$ are equal on that diagonal. Indeed a zero constant paired with a nonzero one gives a finite zero only on one side. In all other cases equality also follows from proportionality. Both diagonal equalities would force $X=Y=0$, a contradiction.

## One zero pairing with two oscillators

The case $R=0$ means the two binary vectors are parallel. Each square has the form $2D(\alpha_i X A+\beta_j Y B)$. At any shared nonzero target of the ratio $A/B$, the two participating linear forms in parentheses are proportional with negative real ratio. Their weighted inverse roots do not cancel. The same proportionality applies in the force contractions at the zero, since the two multipliers change by the same factor.

For incommensurable frequencies one obtains a simple target divisor by varying one independent exponential while keeping the other generic. For commensurable frequencies suppose $A/B$ varies. A target reached with $AB\ne0$ gives a simple or double zero. Indeed the derivative of the ratio's numerator at tangency vanishes and the second derivative is nonzero unless $a=b$, when a tangency would make the oscillators proportional by uniqueness. At a double zero the derivative vector is parallel to $W$ and null, giving $S=T\ne0$, incompatible with the required $T=2S$. These statements still hold for nonconstant $D$ by taking the independent polynomial variable at a generic value. We use $W''=0$ here.

A target of the reduced ratio attained at a common zero of $A,B$ gives a triple zero, since the slopes cancel and $a\ne b$. With $x_1,y_1$ the slopes of $x,y$ there, $x_1+y_1=0$. Write $J=a x_1+b y_1\ne0$. Then $s\sim-J\xi^3/3$, $L\sim J\xi,\ Z\sim J$ in the notation above. Matching the coefficients of $2F'''$ and $aT_A+bT_B$ requires $-105/4=-9$. Other simple zeros there have lower singular order.

There are at least two distinct finite nonzero targets. If none occurs for $\eta\ne0,\infty$, the rational map $A/B$ omits both, hence takes them at zero and infinity. Different frequency indices have only zero or infinite endpoint ratios. Equal indices therefore apply, and two omitted targets force both pairs of masses to be tied within the pairs. Indeed the two ratios of offsets are negative and only when both are $-1$ do the four targets reduce to two. The two distinct forms are then proportional to the two opposite exponential monomials. Their nonzero reciprocal terms are in the same half-power class but have different exponential powers. For each form $P_*=e^{\lambda\tau}$ up to a constant, one gets
$$
           T_A+T_B=-F'-2\lambda F,\qquad
                  F\propto (D P_*)^{-1/2}.
$$
For nonconstant $D$ the common simple zero of $D$ is already impossible by independence of the two monomials in the leading coefficient over the independent $\eta$. For $D=1$, equation (8) fails separately on each half-power, since $a=-\lambda^2$ gives respective coefficients $3\lambda^3/4$ and $3\lambda^3/2$ after division by $F$.

If $A/B$ is constant, $A=B$ and $X/Y$ varies at the generic point of the divisor. The total weighted reciprocal coefficient is nonzero there. Distinct linear forms in $X,Y$ have separate zero loci and proportional groups have negative square ratios. Thus any simple zero of $AD$ gives the contradiction, and the remaining single-monomial case fails by the same coefficient comparison.

Suppose instead $X=0$, interchanging binaries for $Y=0$. The two terms in each row have opposite real square ratio. They are proportional throughout the radial identity, with noncancelling inverse-root multipliers. Each square has form $2\beta_j B(Y D+\alpha_i R A)$. The factor $Y D+\alpha_i R A$ has a zero with the other row factor nonzero. If $D$ varies, take its linear zero in the independent polynomial variable. Otherwise take a preimage of the nonzero target in the exponential variable. A simple zero with $B\ne0$ is impossible and a double zero with $B\ne0$ has $d'$ parallel to the second binary, giving $S=T\ne0$ as above.

If $B$ vanishes there too, the other row has a simple zero. For a simple first factor the chosen row has a double zero with $d=0$, hence no force coefficient at the order needed to match $F^{(5)}$. For a double first factor we have $D=1$ and $A'=0$ at the point. Then $s$ has a triple zero. In this last case $P\cdot d/s\sim-1/(a\xi^2)$ since $P=-W$ at the point and $P+W\sim a W\xi^2/2$. Thus $aT_A$ has leading term $-7F/\xi^3$ while $bT_B$ is less singular. This disagrees with $2F'''$ whose leading term is $-105F/(4\xi^3)$. The extra simple zeros are of lower singular order.

## One oscillator and a weaker pole

Here $B,D$ are affine and the comparison uses (9). For $Y=0$ the affine column argument in the linked proof works without any ratio restriction. If $X=0$ and $Y\ne0$, use the row argument just given with the independent $\tau$ chosen where $B\ne0$. If $R=0$, use the same target comparison for $\alpha_i X A+\beta_j Y B$. A target with a multiple preimage under the oscillator must be constant in the independent variables, so $B$ is constant and the derivative at a double root is parallel to $W$. In each case the coefficient $S=T$ excludes that root.

If all three pairings are nonzero, the finite targets of $A$ at a generic value of the polynomial time variable are
$$
             -\frac{\beta_j Y BD}{\alpha_i(XD+\beta_j RB)}.
$$
With two finite columns their column numerators after division by $XD+\beta_j RB$ are distinct. If both rows had two shared targets, the row multiplier would have to be $-1$ and the columns would be opposite. This would require
$$
                (\beta_3+\beta_4)XD+2\beta_3\beta_4 RB=0 .
$$
In that case $B=D$ and $m_1=m_2$. This particular tie is treated below. Otherwise at least one target is unique, including the case where one column is identically infinite.

A target which is not constant as a function of the independent time variable has a simple preimage divisor. A constant target forces $B,D$ both constant since its reciprocal is a nonzero multiple of $X/B+\beta_j R/D$. Two reciprocal affine functions can have constant nonzero sum only if both are constant. Thus at a repeated preimage of a nonzero constant target $Q'=W'=P'=0$, giving $S=T\ne0$. Thus any unique target gives a contradiction.

In the tied case the two row targets are opposites. At each shared target the two vanishing squares are proportional. Their ratio at $A=0$ is the negative real number $\beta_3/\beta_4$. Both contributions to $F$ therefore cannot cancel. For a simple preimage this suffices. For a double preimage $B=D=1$ by the reciprocal argument, and the coefficient $S=T$ applies to both, so the mismatch has the same noncancelling multiplier. This excludes the final natural scale.
