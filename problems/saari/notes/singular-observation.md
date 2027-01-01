# The singular part of the inertia observation map

Here all masses are fixed and positive. Two tests apply to any body count in three dimensions. The first is at a single central configuration. The second concerns loss of rank along a trajectory. They have different hypotheses. Neither assumes that the masses are distinct.

## 1. A sixth derivative test at a central configuration

Work in the centered Euclidean configuration space with inner product $\langle q,p\rangle=\sum_i m_i q_i\cdot p_i$. Let $v=\dot q$, $I=\|q\|^2$, $e=ij$ with $i<j$, $q_e=q_i-q_j$, $r_e=|q_e|$ and $w_e=Gm_i m_j$. Use the positive potential $U=\sum_e w_e/r_e$. The positive self-adjoint operator $A=A(q)$ on centered label lists acts separately on each physical coordinate. Its defining form and Newton's equation are
$$
       \langle p,Az\rangle=\sum_e w_e r_e^{-3}p_e\cdot z_e,\qquad
       \ddot q=a(q)=\nabla U(q)=-Aq .
$$
All inner products and derivatives of the potential refer to the mass metric.

**Theorem.** At a collision-free instant suppose $Aq=\lambda q$ and $Av=\lambda v$. Then
$$
             I''=I^{(4)}=I^{(6)}=0
$$
at that instant if and only if the motion is a relative equilibrium. In particular this applies when the positions form a central configuration and $v_i=Tq_i$ for any one linear map $T$ of physical space. It also applies with just $Aq=\lambda q$ if no centered eigenvalue of $A$ exceeds $\lambda$.

Indeed $\lambda=U/I>0$. Write $H=D^2U$ as an operator. Its form is
$$
 \langle p,Hz\rangle=-\langle p,Az\rangle+
              3\sum_e w_e r_e^{-5}(q_e\cdot p_e)(q_e\cdot z_e).
$$
The virial and energy identities give $I''=2\|v\|^2-2U$ and $I^{(k+2)}=2U^{(k)}$ for $k\ge1$, with time derivatives on both sides. Thus $I''=0$ gives $\|v\|^2=\lambda I$. At the central configuration,
$$
 \tfrac12 I^{(4)}=U''=
 \langle v,(\lambda\,\mathrm{Id}-A)v\rangle+
            3\sum_e w_e r_e^{-5}(q_e\cdot v_e)^2 .                  \tag{1}
$$
Under either spectral hypothesis, vanishing forces both $Av=\lambda v$ and $q_e\cdot v_e=0$ for every pair. In particular $q^{(3)}=Hv=-\lambda v$.

For the next step keep $\lambda$ fixed and split $U+\lambda I/2$ into a quadratic part and a sum of functions of the squared lengths $s_e$. Use the operator $A_0$ evaluated at the instant in question. Exactly, for nearby times,
$$
 U+\lambda I/2=\tfrac12\langle q,(\lambda\,\mathrm{Id}-A_0)q\rangle
         +\sum_e w_e\left(s_e^{-1/2}+\frac{s_e}{2r_e(0)^3}\right).
$$
We have put the instant at zero. The quadratic part has zero fourth derivative since one factor in every product derivative has order at most two and $q,v,-\lambda q$ are killed by $\lambda\,\mathrm{Id}-A_0$. Each summand in parentheses has zero first derivative in its scalar argument there, and $s'_e=0$, $s''_e=2(|v_e|^2-\lambda r_e^2)$. Hence
$$
 \tfrac12 I^{(6)}=U^{(4)}=
              9\sum_e w_e r_e^{-5}(|v_e|^2-\lambda r_e^2)^2 .       \tag{2}
$$
The vanishing of $I^{(4)}$ was used on the left.

Now $q_e$ and $v_e/\sqrt\lambda$ are perpendicular and have equal lengths on every edge. By double centering the two lists have identical Gram matrices. There is a linear isometry from the span $P$ of the positions onto the span of the velocities taking $q_i$ to $v_i/\sqrt\lambda$. Its projection onto $P$ is skew by polarization of the perpendicularity relations and centering. Rank three is impossible since a skew map of an odd-dimensional space is singular. In rank two the two planes intersect in at least a line, so one singular value of the projected map is one. Both singular values of a skew map of a Euclidean plane coincide. Thus the map is a quarter turn in that plane. In rank one the line maps to a perpendicular line. In both cases we have $v_i=\sqrt\lambda Jq_i$ for a quarter turn in one common plane. Rotation at this rate solves the equations through the given data by the central equation. Uniqueness and the trivial converse finish the proof.

The velocity assumption holds when the points are affinely independent, because every centered velocity list then has the indicated form $Tq$. The restriction genuinely matters in (1). For three unit masses with $G=1$ at abscissas $-1,0,1$, the central eigenvalue is $5/4$ and the transverse mode with coefficients $1,-2,1$ has eigenvalue $3$. Rescale that mode to $\|v\|^2=U$. Every $q_e\cdot v_e$ vanishes, yet $U''<0$.

## 2. A lower bound for nonrigid motions

Assume from now on that inertia is constant on an interval. Normalize $I=1$ and write $u=U=\|v\|^2>0$. The solutions extend analytically to all real time with compact phase closure. Indeed positivity gives $r_e\ge w_e/u$ and the two fixed norms bound the positions and velocities. Define $R_j$ as the rank, at fixed masses, of the differential of $(I,I',\ldots,I^{(j)})$ with respect to all centered initial data. One differentiates in the ambient phase space before evaluating at the orbit. Set
$$
        g=a+u q,\qquad
        \langle q,v\rangle=\langle q,g\rangle=\langle v,g\rangle=0 .
$$

**Theorem.** On a relative equilibrium $R_j=3$ for every $j\ge2$. On a nonrigid constant-inertia orbit $R_3=4$ off a discrete set of times. If the angular momentum is nonzero, $R_4=5$ off a discrete set. The last conclusion also holds at zero angular momentum unless the motion is periodic and lies in a fixed three-dimensional linear subspace $W$ of the centered configuration space with
$$
                 \sum_i m_i x_i\times y_i=0
                       \qquad(x,y\in W).                           \tag{3}
$$
In this remaining case, if $R_4\le4$ throughout, $H(q(t))W\subseteq W$ at all times.

The distinction between the dimension of a subspace of configuration space and the physical dimension is important. In (3) one point of $W$ is a complete list of $N$ positions. The condition is stronger than vanishing of angular momentum at each instant.

First consider any centered motion that is a finite trigonometric sum in one common frequency, allowing a constant term. If the potential is constant then every distance is constant. To see this, put $z=\exp(\mathrm i\omega t)$ for that frequency. The squared lengths are Laurent polynomials, real on the circle, and every nonconstant one has a pole at infinity by conjugate symmetry of its coefficients. Start with positive square roots on a real time arc and continue the reciprocal roots along a common path to infinity avoiding the finitely many zeros and poles. The identity for $U$ continues. Every varying term tends to zero, while the constant terms retain their original values. This contradicts positivity on the starting arc if any term varied.

In particular if $g$ vanishes identically, $q''=-u q$ gives that trigonometric form. Constancy of lengths and the harmonic formula give the perpendicularity and equal-length conditions at the end of the previous proof with $\lambda=u$. Thus the motion is a relative equilibrium. On any such rotation $a=-u q$ and for arbitrary variations $\delta U=-u\,\delta I/2$. As $I''=4E+2U$ with $E=\|v\|^2/2-U$, the variation satisfies $\delta I''+u\,\delta I=4\delta E$ with $\delta E$ constant. This bounds all the ranks by three.

For the reverse test the first five rows, each divided by two, have position and velocity parts
$$
 \begin{array}{c|cc}
    &q\text{ variation}&v\text{ variation}\\ \hline
 I &(q)&0\\
 I'&v&q\\
 I''&-a&2v\\
 I'''&Hv&a\\
 I^{(4)}&q^{(4)}+Ha&2Hv .
 \end{array}                                                     \tag{4}
$$
For the last row differentiate $\langle v,Hv\rangle+\langle a,a\rangle$ and use $q^{(4)}=D^3U[v,v]+Ha$, identifying a covector with its vector. The first three rows are independent. Wherever $g\ne0$, $q,v,a$ are independent, so the fourth adds one. This proves the assertion about $R_3$ by analyticity.

Suppose $R_4\le4$ along a nonrigid motion. On an interval where $g\ne0$ the velocity part of the last row forces $q^{(3)}=Hv\in\operatorname{span}(q,v,a)$. The coefficients in this linear combination are analytic there. Uniqueness for the linear equation shows that the span is fixed, say $W$. The motion lies in $W$ for all times by analyticity. The position part of the last row gives $Ha\in W$ since $q^{(4)}\in W$. Together with $Hq=-2a$ and $Hv\in W$ this gives the asserted invariance, extended across isolated zeros by continuity.

Choose an orientation of $W$ and let $\times_W$ be its cross product in the mass metric. There is a fixed linear map $B:W\to\mathbb R^3$ defined by $B(x\times_W y)=\sum m_i x_i\times y_i$, since the right side is alternating bilinear. For the unit normal $n=q\times_W v/\sqrt u$ we have
$$
      Bn=L/\sqrt u,\qquad n'=q\times_W g/\sqrt u .
$$
Where $g\ne0$, $n'$ is a nonzero multiple of $v$. Hence $Bv=0$ everywhere. If $B\ne0$, $q$ lies in an affine plane of $W$, by any nontrivial scalar component of $Bq$. A positive constant speed curve on this plane's intersection with the unit sphere traces a circle uniformly. If its center were nonzero, all lengths would still be constant by the trigonometric argument. The force operator would then be fixed and invertible on centered lists, so averaging $q''=-Aq$ over a period makes the center zero. For a circle with center zero we have $q''=-u q$, which was already settled. Thus $B=0$, proving (3) and in particular $L=0$.

## 3. Periodicity in the exceptional subspace

On the unit sphere in $W$ consider the set of collision-free points with potential $u$. It is compact and semialgebraic. One may introduce positive reciprocal lengths, impose their defining equations and project. It has empty interior for the nonrigid motion under consideration. Otherwise a short great-circle arc in any direction in an open patch has constant potential. The trigonometric argument forces each squared length to be constant along every such arc. Each quadratic length form is then constant on the patch and hence on the whole sphere by analyticity. Along the actual motion $A$ would be fixed. For every $x\in W$, $\langle x,Ax\rangle=u\|x\|^2$ follows by homogeneity and the fixed lengths on the unit sphere. Moreover $AW\subseteq W$, since the actual positions span $W$ and their accelerations lie there. This again gives $a=-u q$.

The set therefore has real dimension at most one. It has finite length by finite semialgebraic cell decomposition into points and arcs on which each of the three coordinates is monotone. The length of each arc is bounded by the sum of the coordinate variations. Our regular curve has unbounded traversed length on positive time, so it repeats a point. At a repeated point the tangent lines of the two visits might differ. To avoid that issue, remove the finitely many endpoints and singularities in a smooth decomposition of the set. Each of the removed points has discrete preimage under the immersion. If no point on an open arc repeated, the length on the complement of those discrete times would be bounded by the total length of the arcs. Hence there are two visits on one smooth arc at the same point. The velocities agree up to sign by constant speed. Opposite velocities would give a time-reversal symmetry by uniqueness, forcing zero velocity at the midpoint. Equal velocities give a period.

Here the singular observation set means the states where the common kernel of the differentials of **all** inertia derivatives, including order zero, contains a direction beyond infinitesimal rotations. A nonrigid constant-inertia orbit lies in that set. Its time vector kills every derivative. If this vector were generated by rotation, the phase point would rotate uniformly by covariance of the force and uniqueness. This would contradict nonrigidity.

Thus at nonzero angular momentum it suffices to exclude nonrigid orbits on the part of the singular observation set where the first five rows are generically independent. At zero angular momentum the low-rank alternative leaves a periodic motion subject to (3) and to invariance under the entire Hessian along the curve. This argument does not rule out that alternative.
