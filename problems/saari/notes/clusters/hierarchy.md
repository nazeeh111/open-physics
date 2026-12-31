# A binary much smaller than its own triple

Use the [normalization and partition](compactness.md). Let 123 be the triple. At some sequence of instants suppose its diameter divided by the shortest distance tends to infinity. Translate those instants to zero. Take 12 as the tight binary, of size comparable to $\epsilon=1/U$. Set $x=q_1-q_2$ and let $y$ be the displacement of body 3 from the center of 12. Write $L=|y(0)|$. Then $L\to0$ and $\epsilon/L\to0$. Body 4 stays a distance bounded below from the whole triple.

We show that after rescaling by $L$ the exterior position $y/L$ executes a limiting circle, whereas the fast binary forces it onto one fixed line. No a priori orbital stability assumption on the satellite is needed.

## The exterior velocity cannot be too large

Choose $c=\max(1,\sqrt L|\dot y(0)|)$ and $T=L^{3/2}/c$. Set $s=t/T$, $Y(s)=y(Ts)/L$. On the initial interval where $1/2<|Y|<2$ and $|x|<L/8$, potential constancy gives $|x|\asymp\epsilon$ since the two satellite terms are $O(1/L)$. The last exit condition therefore cannot occur there. We have $|Y'(0)|\le1$ and $Y''=O(1/c^2)$. This gives a common short interval around zero with those bounds. On a subsequence $Y$ converges in $C^1$ there. The bound on all physical speeds gives $c^2=O(L/\epsilon)$.

Let $w=m_1m_2$, $\nu=w/(m_1+m_2)$, $W=U-w/|x|$ and $E_b=\nu|\dot x|^2/2-w/|x|$. The difference of the two exterior accelerations on the binary is $O(\epsilon/L^3)$ by the mean value theorem. Consequently
$$
 L|E_b(t)-E_b(0)|=O(\sqrt{\epsilon/L}/c),\qquad
  (\nu |x|^2)^{\displaystyle\cdot\cdot}=4E_b+2w/|x|+O(\epsilon^2/L^3).
$$
The first bound uses $|\dot x|=O(\epsilon^{-1/2})$ over time $O(T)$. Multiply the second identity by $L$. Its left side tends to zero in distributions in $s$: integrate by parts twice against a fixed compactly supported test function and use $L\epsilon^2/T^2=c^2\epsilon^2/L^2=O(\epsilon/L)$. The error tends to zero too.

It follows that $LW$ differs from the constant $L(U+2E_b(0))$ by a term tending to zero in distributions. But $LW$ converges uniformly to $(m_1+m_2)m_3/|Y|$ with limiting masses. Testing against functions of integral zero shows that $|Y|$ is constant. A subsequence with $c\to\infty$ would give a straight line of unit speed, impossible. Take $c$ tending to a finite positive value. Then
$$
 Y''=-\frac{m_1+m_2+m_3}{c^2}\frac{Y}{|Y|^3}
$$
in the limit. The satellite displacement therefore turns at nonzero angular speed.

## The fast binary forces the opposite conclusion

Use $L$ as length unit and $L^{3/2}$ as time unit on the short interval. The binary has size comparable to $\epsilon/L\to0$. Both its center and the satellite have bounded velocities in these units, since the triple center has bounded original speed and $Y'$ is bounded with $c$ bounded. The fourth mass has bounded scaled velocity and leaves every bounded region in the new units. In these units $K=U=L/\epsilon$.

The fast-frame argument in [the single-binary proof](single.md), starting at “The fast frame”, now applies. To make clear its uniformity here, translate the instantaneous exterior positions to their initial values as parameters and use increments as unknowns. Every reciprocal displacement involving the fourth mass and any bounded increment $v$ is of the form
$$
 D^{-1}(1+2D^{-1} e\cdot v+D^{-2}|v|^2)^{-1/2}
$$
with $e$ unit and $D\to\infty$. This is uniformly analytic with all nonconstant Taylor coefficients tending to zero. All other exterior distances stay bounded away from zero. The binary radial estimates and normal convergence only require the common bounds on speeds, separations and derivatives of the exterior force. They are unchanged on this smaller interval. At any interior time only the satellite contributes to the limiting second harmonic. Its vanishing requires the satellite displacement to be parallel to the same fixed binary normal. This contradicts the limiting circle, excluding the hierarchy.
