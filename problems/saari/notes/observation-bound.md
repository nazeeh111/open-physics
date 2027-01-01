# A rapid passage cannot be hidden in a polynomial trend

**Theorem proposed for review.** Let $N\ge2$. Fix a nonnegative integer $d$, a fraction $0<\eta\le1$ and a time parameter $0<\ell\le 1/4$. There are constants $c>0$ and $C<\infty$ depending only on these choices and $N$ with the following property. Take arbitrary positive masses and any collision-free Newtonian initial state in three dimensions. Define the rates and the interaction weight at time zero by
$$
 V=\max_{i<j}\frac{|v_i-v_j|}{r_{ij}},\qquad
 \Omega^2=\max_{i<j}\frac{G(m_i+m_j)}{r_{ij}^3},\qquad
 W_\eta=\sum_{|v_i-v_j|\ge\eta V r_{ij},\,i<j}
                   \frac{Gm_i m_j}{r_{ij}} .
$$
If $V\ge C\Omega$, the solution exists without collision for $0\le t\le\ell/V$. For every real polynomial $P$ of degree at most $d$,
$$
 \begin{aligned}
 \sup_{0\le t\le\ell/V}|U(t)-P(t)|&\ge c W_\eta,\\
 \sup_{0\le t\le\ell/V}|I(t)-P(t)|&\ge c W_\eta/V^2 .
 \end{aligned}                                                        \tag{1}
$$
The two polynomials may be chosen independently. Here $U$ is the positive magnitude of gravitational potential energy and $I$ the scalar inertia about the center of mass. In particular constant inertia is impossible at that rate, giving the [pair-frequency bound](pair-frequency.md) by a second method. The constants are qualitative. The weight is essential to the scale of the observation. A very light, fast pair need not have a large influence on the total inertia.

A second consequence applies without the speed assumption. Set $L=\max(V,\Omega)$. For each fixed $N,d$ there are a number $a>0$ and an integer $J$ such that, unless $I-P$ vanishes identically, it has at most $J$ real zeros counted with multiplicities in $[0,a/L]$. The same statement holds for $U-P$. This permits unbounded mass and length ratios. The exact [interpolation examples](observations.md) show why a count independent of $N$ cannot work even for the case of a constant $P$.

## 1. A polynomial system on a bounded set of variables

Choose mass, time and length units as in the [pair-frequency proof](pair-frequency.md), giving $G=M=\Omega=1$ at the initial instant. We use real sequences of initial states. Write $d_{ij}$ for each initial distance. For now take a time parameter $h>0$ with $h\le1$ and $hV\le1$, and use $s=t/h$. A prime denotes $d/ds$. We will take $h=1/V$ for (1) and $h=1/L$ for the zero count.

Along any sequence pass to a subsequence on which each ratio of two distances has a limit in $[0,\infty]$. For a graph $H$ of retained forces require
$$
 d_{ij}/d_{ik}\longrightarrow0\quad\Longrightarrow\quad
     ik,jk\text{ have the same status in }H .
                                                               \tag{2}
$$
An edge is either retained at both endpoints or deleted at both. This condition is automatic for the complete graph. We can use the following system for any such graph, with the accelerations summed on $H$ alone.

For each retained pair use its **current** distance $r_{ij}$ to define
$$
 n_{ij}=(q_i-q_j)/r_{ij},\quad b_{ij}=h(v_i-v_j)/r_{ij},\quad
 c_{ij}=h^2 m_j/r_{ij}^3,\quad w_{ij}=m_i m_j/r_{ij},\quad
 p_{ij}=n_{ij}\cdot b_{ij}.
$$
The initial values are bounded: $c_{ij}\le h^2$ and $w_{ij}\le1$ since $d_{ij}^3\ge\max(m_i,m_j)$ and all masses are at most one. Use both orientations for the first three variables. Put $g_i$ for the physical acceleration. Then
$$
 \begin{aligned}
 r_{ij}'&=p_{ij} r_{ij},& n_{ij}'&=b_{ij}-p_{ij}n_{ij},\\
 b_{ij}'&=h^2(g_i-g_j)/r_{ij}-p_{ij}b_{ij},&
 c_{ij}'&=-3p_{ij}c_{ij},\qquad w_{ij}'=-p_{ij}w_{ij}.
 \end{aligned}
$$
The distances themselves are not required as variables. We explain explicitly how to write the force difference as a polynomial with bounded initial arguments.

* The internal pair contributes $-(c_{ij}+c_{ji})n_{ij}$.
* For a third body $k$, when both $d_{ik}/d_{ij}$ and $d_{jk}/d_{ij}$ are bounded along the subsequence, use the two terms
$$
 -c_{ik}(r_{ik}/r_{ij}) n_{ik}+c_{jk}(r_{jk}/r_{ij}) n_{jk},
$$
omitting any deleted edge. Each retained ratio is a new variable $R$ with equation $R'=R(p_{\rm num}-p_{\rm den})$, with subscripts referring to the numerator and denominator edges.
* Otherwise both ratios diverge. Condition (2) says both source edges are retained or both deleted. In the retained case put $t=r_{ik}/r_{jk}$ and $a=1/(1+t)$. Initially $t\to1$. Add $t'=t(p_{ik}-p_{jk})$ and $a'=-a^2 t'$. The contribution is
$$
   -c_{ik}\big[n_{ij}-(1+t+t^2)\,
            \big(n_{ij}\cdot a(t n_{ik}+n_{jk})\big)n_{jk}\big]. \tag{3}
$$
Indeed
$(r_{ik}-r_{jk})/r_{ij}=n_{ij}\cdot(r_{ik} n_{ik}+r_{jk}n_{jk})/(r_{ik}+r_{jk})$
by the difference of squares. Factoring $1-t^3$ in the source expression gives (3).

This defines a finite polynomial system with all initial arguments bounded on our subsequence. The choices of formulas are held fixed for its whole short-time evolution. Give $n$, all ratio variables and $w$ degree zero, $b$ degree one and $c$ degree two. Every differentiation increases weighted degree by one. The positive potential of the retained system, $\sum_{ij\in H,\ i<j} w_{ij}$, has degree zero.

There is a common small interval of scaled time on which these variables stay bounded and all retained distances remain between half and twice their initial values. This follows by polynomial local existence on a compact set and integration of the logarithmic distance equations. More precisely first use the system on the actual interval of existence. Bounded variables and the positive lower distance bounds prevent exit before the common interval ends, by the usual continuation criterion for each fixed collection of initial data. If $h\to0$ on the complete graph, then the limiting $c$ variables vanish and the solution for $n,b$ is that of straight motion. Since $|b_{ij}(0)|\le1$, every limiting relative distance stays between $3/4$ and $5/4$ on $[0,1/4]$ in its own initial length units. All ratios and other displayed variables stay bounded on that interval in the limiting polynomial system. Continuous dependence then supplies the entire interval for late members. This argument includes sequences of unbounded absolute separations.

## 2. Uniform observability from a polynomial derivative relation

Let $P_j$ denote the $j$th derivative of the potential polynomial along a system from Section 1. Fix $k\ge1$. By the ascending chain condition, for some $m\ge k$ there is an identity
$$
                      P_{m+1}=\sum_{j=k}^m a_j P_j.               \tag{4}
$$
Every coefficient $a_j$ may be taken homogeneous of weighted degree $m+1-j>0$: keep just the component of total degree $m+1$ in a polynomial ideal relation. In particular each coefficient is bounded on the above time interval, and tends to zero at the initial instant if **all retained** $b,c$ tend to zero. Differentiating repeatedly shows that for every fixed $n>m$ the same conclusion holds for $P_n$ with coefficient degrees $n-j$.

We record a simple real consequence. If a scalar function $f$ on a fixed interval starting at zero satisfies
$$
 f^{(m+1)}=\sum_{j=0}^m a_j(s)f^{(j)},\qquad |a_j(s)|\le B,
$$
then its initial derivatives through order $m$ are bounded by a common multiple of its supremum norm. Indeed normalize a purported failing sequence by the largest absolute initial derivative through order $m$. The first-order system and Grönwall's inequality give uniform bounds and equicontinuity through order $m$. A subsequence converges in these derivatives, while the functions themselves tend uniformly to zero. Integration of each derivative identity gives all limiting derivatives zero, contradicting the normalized initial vector. In our polynomial system all higher derivatives of the coefficients are bounded on a common interval, so this also bounds each further fixed derivative at zero.

Applied with $k=d+1$, this argument gives the asserted control for $U-P$ in scaled time. It applies also to $h^{-2}(I-P)$, since $(h^{-2} I)'''=2 U'$ by the virial identity with $s$ derivatives. In this case substitute $2P_j=(h^{-2}I)^{(j+2)}$ in (4). All the involved derivatives of the polynomial trend vanish.

For the asserted zero count, if a nonzero solution of this bounded linear equation has at least $m+1$ zeros counting multiplicity in $[0,l]$, repeated Rolle gives a zero of each derivative through $m$ there. Its largest supremum norm over those derivatives is bounded by $\max(l,l(m+1)B)$ times itself. This is impossible for sufficiently small $l$ unless the function vanishes identically. Use $m+2$ in place of $m$ for the shifted equation. If no uniform time and count existed one could take intervals of length tending to zero with counts tending to infinity, then extract the bounded-system subsequence of Section 1. This proves the uniform assertion.

## 3. Proof of the two observation bounds

If either estimate fails, choose a sequence with $V\to\infty$ in the normalized units, $h=1/V$, and with the corresponding supremum divided by its proposed scale tending to zero. The existence assertion allows us to use the full interval $[0,\ell]$ in $s$, by Section 1. Take limits of all bounded initial polynomial variables along a subsequence. Call the edges with nonzero limiting $b$ fast and the others slow. The slow graph $H$ satisfies (2) by the triangle inequality applied to the position and velocity differences, as in the pair-frequency proof. Every edge counted in $W_\eta$ is fast for all sufficiently late members.

Let $W$ be the sum of the **initial** weights of the fast edges. It is positive and at least $W_\eta$. By Section 2, the assumed small supremum forces
$$
                     U^{(j)}(0)/W\ \longrightarrow\ 0
                             \qquad(j\ge d+1)                      \tag{5}
$$
for each fixed derivative in $s$. In the inertia case take the derivative of order $j+2$ of $h^{-2}(I-P)$.

Use the reduced solution $Q$ obtained by deleting the fast forces from the actual solution $q$, with identical initial data. For every fixed $j$ one has
$$
          [s^j](U_H(q)-U_H(Q))=O(h^2 W).                          \tag{6}
$$
This is exactly the [mass adjoint estimate](pair-frequency.md) in bounded-sequence notation. To recall why no Puiseux choice is needed here, use $O(d_{ij})$ for the differences of any controlled coefficient in the family. The proof of the force derivative bound there uses only boundedness of ratios or convergence to zero, precisely the subsequence choices here. Every fixed Taylor coefficient of the difference of the two position lists paired with a controlled array is $O(h^2 W)$. The direct term uses pair antisymmetry and $m_i m_j d_{ij}/d_{ij}^2=w_{ij}$. Moving each Taylor coefficient of the symmetric slow force Jacobian to the controlled array preserves its difference bounds. Induction in the Taylor order proves (6). All constants may depend on the fixed order and the subsequence.

For the actual fast terms, pass to limits $\lambda_e$ of $w_e(0)/W$ for all fast edges. They are nonnegative and sum to one. By the straight-motion limit in Section 1 the normalized fast potential has limiting Taylor coefficients those of
$$
             \Phi(s)=\sum_{e\ \mathrm{fast}}
               \frac{\lambda_e}{|n_e^*+s b_e^*|},
$$
where the stars indicate the limits of the initial vectors. Thus (5) and (6) give $U_H(Q)^{(j)}(0)/W\to-\Phi^{(j)}(0)$ for every $j\ge d+1$.

Now use (4) in the **slow system alone**, with $k=d+1$. Every retained $b,c$ tends to zero initially. Consequently (4) and all its successive differentiated forms imply $U_H(Q)^{(j)}(0)/W\to0$ for all $j>m$, since the preceding normalized derivatives for $k\le j\le m$ have finite limits. For an empty slow graph the same conclusion is immediate. Hence $\Phi$ is a polynomial near zero. As in the pair-frequency bound, the positive terms of $\Phi$ either diverge at a first positive denominator zero or tend together to zero at positive infinity. Neither is possible for a polynomial with value one at zero. This contradiction proves both assertions of (1).

## 4. What the uniformity means

This proof works at one instant of an arbitrary trajectory. The normalization of time depends on the largest rate but not on whether a particular pair has large or small mass. The lower bound is relative to the gravitational weight of the rapidly moving edges. Existence of a positive constant follows by the sequence contradiction. No practical detection threshold, time of observational resolution or estimate on noisy data is claimed. In particular a failure to detect changes below floating-point precision cannot be used to infer rigidity.
