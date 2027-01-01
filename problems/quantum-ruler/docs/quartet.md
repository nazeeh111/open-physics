# How much four-spin entanglement do two correlations force?

Consider the **reduced state** of four spin-half sites in order $A,B,C,D$. It can be the aligned mean of many such states. A biseparable state is a mixture of products across any of the seven bipartitions. The cut can change in every term. Let $w$ be the least weight of genuinely four-partite entangled pure vectors in any decomposition. We will minimize $w$ again over all four-site states consistent with the measurements.

There is a closed answer near two singlet dimers. Both observables can be extracted from equal-time **two-spin** traces. No equilibrium assumption, magnetic exchange, or four-body correlator is needed.

Write $d_{ij}=\mathbf S_i\cdot\mathbf S_j$, $T_{ij}=3/4+d_{ij}$ for the projector onto the triplet, and define

$$
Q=(T_{AB}+T_{CD})/2,\qquad q=\langle Q\rangle,\qquad a=-\langle d_{BC}\rangle.
$$

Thus $q$ is the mean probability that a strong dimer is outside its singlet, and $a$ measures antiferromagnetic alignment across the bridge. The occupancies of the two strong bonds can differ.

## A decision and an exact minimum

Let $t_*$ be the positive root of $32t^3-4t^2-8t-1=0$, in $(0.61454,0.61455)$. Put

$$
b(t)=\frac{\sqrt{(2t-1/2)^2+3/4}-(2t-1/2)}2,\qquad
b_*=b(t_*),\qquad R_c=\frac12+\frac{3}{8b_*}.
$$

For all physical observations with $0<q\le1/6$ and $a\ge0$, put $R=a/q$. The **minimum forced weight** is

$$
w_{\min}=
\begin{cases}
0 & R\le 2t_*,\\
(a-2t_*q)/b_* & 2t_*<R\le R_c,\\
q+4(a-q/2)^2/(3q) & R>R_c .
\end{cases}
$$

At $q=0$ only $a=0$ is possible. At any $q$, $a>2t_*q$ suffices for genuine entanglement. The lower bounds above continue to apply for positive $a$ outside the stated range. Attainability is a **local** result. Specifying translation, a Hamiltonian or additional shared-site marginals could raise the minimum. A common rotation average preserves the two numbers and the upper constructions for the minimum.

For the [interval example](../examples/bridge.json) the sharp answer lies between **0.1650256410 and 0.1650256411**. This is a design case containing a concrete state on an extended chain. For the [published copper nitrate bond fits](bridges.md) the minimum is zero.

## Physical feasibility comes first

Let $p=3/4-a=\langle T_{BC}\rangle$. Restrict $p,q$ to $[0,1]$. The feasible region is the union of

$$
(p-3/4+q/2)^2\le 3q(1-q)/4
\qquad\text{and}\qquad
q\ge1/4,\quad p+q/2\ge3/4 .
$$

To prove necessity, project a pure vector onto the $BC$ singlet and normalize the projection to $\phi$ when nonzero. In that sector $\langle Q\rangle_\phi=3/4$. Inserting $Q+(I-Q)$ and applying Cauchy twice bounds the overlap by $\sqrt{3q/4}+\sqrt{(1-q)/4}$. Squaring bounds $1-p$. For a normalized projection onto the $BC$ triplet, $Q$ compresses to $3/4+(\mathbf S_A+\mathbf S_D)\cdot(\mathbf S_B+\mathbf S_C)/4$, which is at least $1/4$ by addition of two spins of size at most one. For $q<1/4$ the corresponding overlap is at most $\sqrt{q/4}+\sqrt{3(1-q)/4}$. Squaring bounds $p$. Purification gives the same arguments for mixed inputs.

For sufficiency, use the two-dimensional total-spin-zero sector. In the basis of two singlets and of two triplets coupled to spin zero, with a suitable sign for the second vector,

$$
Q=\begin{pmatrix}0&0\\0&1\end{pmatrix},\qquad
-d_{BC}=\begin{pmatrix}0&\sqrt3/4\\\sqrt3/4&1/2\end{pmatrix}.
$$

Indeed $d_{BC}$ has mean zero and second moment $3/16$ in the first vector, and $d^2=3/16-d/2$. Varying the relative phase fills the ellipse at fixed $q$. The fully polarized state has $(p,q)=(1,1)$ and the ellipse touches $p=1$ at $q=1/4$. Convexity fills the rest.

## Sharp support of the biseparable set

Consider $W_t=d_{BC}+t(T_{AB}+T_{CD})$. We claim $W_t$ has nonnegative expectation on all biseparable states for $t\ge t_*$. It suffices to test pure products.

* **$B$ and $C$ are split.** Write $m_i=\langle\mathbf S_i\rangle$. Then $\langle d_{BC}\rangle\ge-(|m_B|^2+|m_C|^2)/2$. The trace distance of the $B$ marginal from the maximally mixed qubit is $|m_B|$. By contraction under tracing out $A$ and the pure-reference trace-distance bound, this is at most $\sqrt{\langle T_{AB}\rangle}$. The $C$ bound is the same. Thus $t\ge1/2$ suffices.
* **$BC$ against $AD$.** If the two Schmidt amplitudes of $BC$ are $u,v\ge0$, put $y=2uv$. The singlet overlap probability is at most $(u+v)^2/2$, by maximizing over all maximally entangled test vectors. Both spin means have length $\sqrt{1-y^2}/2$. Hence $W_t$ is bounded below in expectation by $3t/2-1/4-\sqrt{1+t^2}/2$, positive at $t_*$ and increasing there and above.
* **$A$ alone, or $D$ alone.** Rotate the isolated spin up. The three-spin operator for $BCD$ is $d_{BC}+t(3/2+S_B^z/2+d_{CD})$. Its one-up block in site order is

$$
\begin{pmatrix}
2t-1/4&1/2&0\\
1/2&t-1/4&t/2\\
0&t/2&t+1/4
\end{pmatrix}.
$$

The first two leading minors are positive throughout the root bracket. The determinant is $3(32t^3-4t^2-8t-1)/64$. In the one-down block replace the three occurrences of $2t,t,t$ on the diagonal by $3t/2$ each. Its leading minors are strictly positive throughout the bracket, already positive at $t=0.61$ with positive-definite slope. The polarized scalars are $1/4+2t$ and $1/4+3t/2$. The conditional operator increases with $t$ since its slope is a compression of a sum of projectors. The null vector in the one-up block at $t_*$ gives a product state attaining $a=2t_*q$ with $q=q_B\ge1/4$ since the isolated spin has singlet probability at most $1/2$ with its neighbor. This also proves sharpness of the coefficient.

Two singlets always give expectation zero. The unrestricted quantum minimum of $W_t$ is $-b(t)$ by the two-dimensional block above. Outside total spin zero at least one strong pair must be a triplet, so the floor is $t-3/4$, greater than $-b(t)$ for $t\ge t_*$. For instance, substitute $3/4-t$ into $x^2+(2t-1/2)x-3/16$ when $t<3/4$.

## Why the weight is attainable

In any pure ensemble at most the genuinely entangled weight can pay for a negative witness. Thus $w\ge(a-2tq)/b(t)$. Substituting $x=1/b(t)$ makes the right side

$$q+(a-q/2)x-3qx^2/16,\qquad x\ge1/b_*.$$

Maximizing this parabola, and using $w\ge0$, gives the displayed branches. The following constructions attain them.

1. Below the critical slope, mix the single-spin-cut saturator with two singlets and a state of zero bridge expectation at $q=1$. The last state can be a product of two spin-one triplets with zero spin mean. A weight $a/(2t_*q_B)$ on the saturator and the remaining required triplet occupation on the last state are feasible for $q\le1/6$.
2. At $t_*$ the ground vector has $q_C=b_*^2/(3/16+b_*^2)>1/6$ and $a_C/q_C=R_c$. Here $b_*>1/5$. For the middle branch use the convex triangle with vertices $(0,0),(q_B,2t_*q_B),(q_C,a_C)$. Both nonzero vertices have first coordinate greater than $1/6$. The weight of the third vertex is exactly the lower bound.
3. On a steeper ray the upper edge of the ellipse has $q'=3/[3+4(R-1/2)^2]$. Mix its singlet-sector vector with two singlets, using weight $q/q'$ on the former. Physicality ensures $q'\ge q$. This realizes the third branch even if $q>1/6$.

In [the implementation](../quantum_ruler/quartet.py) signs relative to the root are decided with rational polynomial tests. In the middle branch the two sides of a root bracket and outward square-root bounds enclose the answer. A printed floor of zero can coexist with a strictly positive algebraic decision below display precision.

## A common-gain experiment

Use the same alignment, nonnegative sampling weights, sites and gain $g>0$ in all channels. Supply full equal-time three-component traces

$$
P=g\langle(\mathbf S_B+\mathbf S_C)^2\rangle,\quad
M=g\langle(\mathbf S_B-\mathbf S_C)^2\rangle,\quad
D=\tfrac g2\langle(\mathbf S_A+\mathbf S_B)^2+(\mathbf S_C+\mathbf S_D)^2\rangle .
$$

Then $P+M=3g$, $a=3(M-P)/[4(P+M)]$ and $q=3D/[2(P+M)]$. The sufficient rule **$M_{\rm lo}>P_{\rm hi}+2.46D_{\rm hi}$** uses the rounded-safe $t=0.615$. The program uses the sharper algebraic test. With neutron data, recovering these quantities requires correct bond Fourier projections or equivalent bond-selective probes, spin components, form factors, backgrounds, relative response, and envelopes on unresolved and elastic intensity. Three generic detector windows cannot simply be assigned these names.

The `qr-bridge/1` record supplies closed simultaneous bands for `weak_sum`, `weak_difference` and `strong_sum_mean`. The positive lower bound on $P+M$ fixes the sign of the common scale. In coordinates $(p,3/2-p,q)$ each channel is scaled by $2g$. A common scale exists iff every upper limit times any other coordinate is at least that other's lower limit times the first coordinate, including zero-coordinate cases. This yields a bounded polygon. Intersect its linear part with the alternative physical region above. To check the ellipse, minimize its quadratic at its center, vertices and edge stationary points. The checker includes every chord between vertices and handles collapsed intervals exactly.

For any $t\ge t_*$ a positive bound proportional to $(M-P-4tD)/(P+M)$ is worst at $M_{\rm lo},P_{\rm hi},D_{\rm hi}$. Its derivatives or cross multiplication give this directly. A physical corner with a sharp solution therefore gives the exact worst case over the bands. An unphysical corner never supplies a positive claim by itself.

With `symmetry` set to `isotropic`, each pair in the aligned mean is invariant under common spin rotations. For any of the four cross pairs, the overlap calculation gives singlet probability at most $1/4+q/2+\sqrt{3q(1-q)}/2$. Such a pair is separable at or below $1/2$, since twirling parallel and antiparallel products realizes this entire interval. For $q\le(2-\sqrt3)/4$ this covers all cross pairs. The stronger `isotropic-translated-dimers` option uses [three consecutive dimers](bridges.md) and $q\le0.1$. Use `none` when these symmetries are unavailable.

For translated dimers the checker also intersects the common-gain polygon with the necessary constraint $a\le0.1+1.5q$ from that three-dimer comparison. For example, $(P,M,D)=(9,21,2)$ implies $(q,a)=(0.1,0.3)$. This is possible for a stand-alone quartet but exceeds the translated limit 0.25. That input is rejected in translated mode. Passing this screen does not prove extension to an infinite chain. The software withholds the optimality flag and the upper bound on the minimum under the added translation restriction.

## Context

[Troiani and Siloi](https://arxiv.org/abs/1206.4928) study energy minima over biseparable spin clusters including a uniform four-site chain. [Sun and collaborators](https://arxiv.org/abs/quant-ph/0501117) analyze pairwise entanglement in dimerized systems. The result developed here optimizes the **weight** forced by two independently bounded observables, with state constructions and an unknown gain. This comparison does not establish priority.
