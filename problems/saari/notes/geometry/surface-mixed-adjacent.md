# A distance surface has no adjacent two-zero divisor at infinity

Suppose the spatial four-body signed distance closure has dimension two. On any divisor at infinity with exactly two homogeneous zero edges sharing a vertex, the two physical lengths cannot both tend to zero. The last section excludes the cases of two units or one unit and a weaker pole. Together these remove the entire divisor pattern. All masses are positive.

Use the moving-frame valuation of [the two-zero argument](two-zeros.md), here with residue field of transcendence degree one and a single independent ratio $y$. The normalization is finite over the signed length variety. Below, subscript zero denotes reduction after rescaling at a generic point of a divisor. Take the homogeneous zeros to be $12,13$ and put $z$ equal to a reciprocal maximal length. The vectors $u=z(q_2-q_1),\,v=z(q_3-q_1)$ reduce to null vectors with nonzero pairing $c$. Their nondegenerate plane suffices for reconstructing a bounded initial frame and its skew derivative as in [the rank-two calculation](curve-two.md). All the scaled-derivative bounds hold, since differentiation of the valuation field uses $z,y$ and finite extensions. If $h=z^\gamma$ is chosen by that rule, $h\to0$ implies some normalized leading inertial velocity is nonzero. Indeed if they all vanish then the logarithmic derivative of $z$ and the derivative of $y$ have zero reduction after multiplication by $h$. Thus the induced derivation on the residue field is zero and the skew frame coefficient kills a nondegenerate plane, forcing it to vanish as well.

Suppose two physical lengths vanish. Their orders must be the same $p>0$ by the potential identity. Put $\ell=z^p$, $D=(z\ell)^2/H$, $E=\ell D$, $H=h^2/\ell^3$ and use the notation of the two-zeros proof under “Both physical lengths vanish”. The equations (5) there and all leading comparisons up to the final use of genericity remain valid here. Specifically they show $H\to0$, and the leading normalized positions follow affine lines. Their two null edge vectors have the form $A u_*, B v_*$ with affine $A,B$ equal to one initially. The leading normalized physical square $P_0$ of 12 satisfies one of the following alternatives.

* $P_0$ is constant and the sum $F_0$ of the four remaining weighted normalized reciprocals is entire.
* $E=1$, $P_0$ is nonconstant linear and $C_0=u_0\cdot v_0=cAB$ is proportional to $P_0$.

## The constant-square cases

At the initial point put $s_e=(z r_e)_0^2$ for the four remaining edges. They range over a curve in the projective plane
$$
                          \sum w_e s_e=0 .
$$
If $F_0$ is entire it is constant by boundedness near infinity. Group the varying squared lengths of the affine lines by equality after normalization at zero. Each group has zero weighted reciprocal sum at zero, by separation of their square classes and of simple rational poles. Thus each group has at least two members, and a two-member group has a nonzero weighted squared sum because its lengths have negative real ratio. A single varying pair is impossible by inertia. A single varying triple is impossible since the weighted sum of the three initial squares cannot be zero with the fourth nonzero. Two varying pairs would require two fixed negative real length ratios in addition to inertia, giving only finitely many projective points. Thus at a generic point either all four squares are constant or all four vary proportionally.

If all four squares are constant, all velocity differences are totally isotropic and a nonzero common velocity direction would be orthogonal to $u_*,v_*$, impossible. Since $h\to0$, this contradicts the time normalization.

If all four vary proportionally, the induced derivation of the residue field vanishes, since a ratio of the four lengths gives a transcendence basis and all ratios have zero derivative. Write $\sigma=(h\delta z/z)_0$ with $h=z^\gamma$ and $\gamma>0$. A physical squared distance of order $-2$ has third derivative in frozen scaled time with leading multiplier
$$
              (-2)(-2-\gamma)(-2-2\gamma)\sigma^3.
$$
This follows by three applications of the product rule to a power of $z$ times a unit. The corresponding normalized leading square is at most quadratic because the leading motion is affine, so $\sigma=0$. Repeating the product rule gives zero leading derivatives at every positive order for all four squares. This reduces to the impossible constant case. This proof also works at $p=0$ in the extension below.

## The exceptional linear square

For $E=1$ one may multiply the initial scale $\ell$ by a unit and take $h=z\ell^3$ so that $P(0)=1$ and $E=1$ exactly. The time change by a unit only rescales the leading time variable by a nonzero constant. Write $q=P_0,\ s=q'\ne0,\ C_0=c q,\ K_0=k s$ with $k=\pm c$. The last assertion follows from $C_0=cAB$ and $K_0=c(A'B-AB')$. Equation (5) of the two-zero argument shows the position coefficients through order $p$ are affine. The coefficients of $P,Q$ through orders less than $p$ are quadratic polynomials or lower. For the coefficient at $p$, use the equations for $D P'''$ and $D Q'''$ with $D=1/\ell$. Let $a=\ell_p\ne0$. The parts with half-integer powers at $q=0$ are
$$
 [P_p]_{1/2}=-\frac{16a\kappa}{3s^2}(\tfrac12 c+k)q^{3/2},
 \qquad
 [Q_p]_{1/2}=\frac{16a\kappa}{3s^2}(\tfrac12 c-k)q^{3/2}.
$$
These follow by integrating the leading right sides three times. All other terms of $P_p,Q_p$ are polynomial. The calculation is the same as in [the last-order residue comparison](all-adjacent.md) with the constant term of $C_0$ set to zero. In particular, at order $p$ the integer-power terms of $f+g$ and $g-f$ are
$$
         \frac{16a\kappa k}{s^2q},\qquad -\frac{8a\kappa c}{s^2q}.
$$
Every other contribution to the right side of the first equation in (5) at this order carries the half-integer class or is zero. Substituting gives coefficient $16a\kappa^2 k c/s$ at $q^{-1}$, nonzero.

On the left, $Z=(Q-P)/\ell$ can be computed as
$$
        Z=P(2W\sqrt P-\ell W^2 P)/(1-\ell W\sqrt P)^2,
                 \qquad W=(U-zF)/(m_1m_2).
$$
Every term of its coefficient at $p$ is algebraic in $\tau$, since the position coefficients through that order are affine and the normalized spectator squares are nonzero as germs at the initial time. This gives a Puiseux expansion at $q=0$ without logarithms. Its third derivative cannot contain $q^{-1}$. The contradiction rules out the exceptional linear square and proves the claim.

## Physical units and weak poles

The remaining cases of [the two-zero proof](two-zeros.md) use genericity of the quadric only at the final affine-line obstruction. All preceding comparisons use the nonzero pairing of $u_*,v_*$, the finite extension of the residue field, and the valuation-preserving clock. A nondegenerate plane was enough at the start of this proof. Thus they give a contradiction or entire $F_0$ with $h\to0$, except in the double-root case of one unit and one weak pole. Entire $F_0$ is impossible by the preceding argument using proportional groups, including the third-derivative rule for the common scale. We now handle the exceptional double root for arbitrary positive masses.

Use the notation of equation (4) in that proof. Thus $0<\delta_0<1,\ \eta=1-\delta_0,\ h=z^\eta$, and $Q_0=q_1(\tau-t_*)^2$ for nonzero $q_1$. The root $t_*$ differs from the initial time. Put $\xi=\tau-t_*$. All coefficients of $Q,J$ through order $\eta$ are in the ring
$$
                       \mathbb C[\xi,\xi^{-1},\log\xi]
$$
of Laurent polynomials with polynomial dependence on a local logarithm. Work over complex constants as in the linked proof. This ring is closed under differentiation and local primitives, by integrating $\xi^k(\log\xi)^j$ term by term. In particular the leading root $l_0$ is a nonzero multiple of $\xi$, so it and its inverse are in the ring.

Here are the recursion details. The scaled positions through order $\eta$ are affine because their accelerations have order at least $2\eta$. In the equation for $Q'''$ the coefficient $f$ of the unit force is
$$
             f=r_*^{-3}\big(1-(B_0 z^{\delta_0}/l+zF)/U\big)^3 .
$$
Through order $\eta<1$ it involves no $F$ and uses only strictly earlier coefficients of $Q$ since $l^{-1}=Q^{-1/2}$ has the prescribed Laurent leading root. All other terms there are products of affine data and derivatives, or above the required order. Three integrations prove the assertion for $Q$ by induction. Then $G=l^{-3}$ has its required coefficients in the same ring. The equation for $J'''$ involves these known coefficients and the affine data, since the terms with factors $z^{2\eta},z^{3\eta}$ have not yet appeared. This proves the assertion for $J$. Its definition by the potential now puts $F_0$ in the same ring, by the nonzero multiplier $2r_*^2/U$ at order $\eta$.

But $F_0$ is algebraic over the rational function field in $\xi$, being a sum of reciprocal square roots of polynomials. A nonconstant polynomial in $\log\xi$ with Laurent coefficients has infinitely many values by winding around zero. Thus $F_0$ is a Laurent polynomial. The two leading vectors $u_0,v_0$ are constant, and their nonzero pairing fixes $s_{23,0}=-2C_0$. The other three leading squares are affine. Indeed by inertia the vector from the 123 center to body 4 has constant square, so its constant velocity has zero square. Consequently $F_0$ is bounded at infinity and has at most an inverse square-root singularity at $\xi=0$. A Laurent polynomial with those properties is constant. The same grouping argument for entire $F_0$ now gives the contradiction. In particular a double root of the weak square was allowed throughout.
