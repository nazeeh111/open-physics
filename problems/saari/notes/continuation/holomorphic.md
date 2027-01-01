# When the complex distances have no singularities

A real solution in a fixed plane can be studied using complex time. An entire extension is a single-valued holomorphic function on the whole complex plane agreeing with the convergent power series about a regular real instant. Real-time completeness does not supply such an extension.

**Theorem.** Consider $N\ge2$ positive Newtonian masses satisfying the [complex force estimate](force-cuts.md), in particular generic positive masses for each $N$. Suppose a real collision-free solution lies in a fixed plane in an inertial barycentric frame. Each of the following suffices for relative equilibrium.

1. All Cartesian positions extend to entire functions of complex time. No assumption about inertia is needed here.
2. All squared distances extend to entire functions, and inertia is constant on a nontrivial real interval.
3. More generally, all squared distances extend to entire functions, and the entire extension of inertia has no common zero with any of them.

The second hypothesis implies the third since the constant inertia is positive. The proof requires no bound on the growth of the entire functions. The force estimate holds outside a proper real algebraic set, with genericity also on each linear hyperplane meeting the open positive orthant.

## 1. The signed lengths

Use $G=1$, centered positions $q_i$, total mass $M$, $s_{ij}=(q_i-q_j)\cdot(q_i-q_j)$ and $r_{ij}^2=s_{ij}$. The dot product is extended bilinearly. The roots start positive on the real interval. Wherever the $s_{ij}$ have a single-valued holomorphic extension to a connected plane domain containing the real germ, so do
$$
 I=\frac1M\sum_{i<j}m_i m_j s_{ij},\qquad
           U=\tfrac12 I''-2E=\sum_{i<j}m_i m_j/r_{ij},
$$
where $E$ is the constant energy and the last equality is initially one of germs. Around any loop avoiding all distance zeros, the right side must return to its original value. Any nonempty subset of roots changing sign would contradict strict positivity of its original contribution at the real base point. Thus every $r_{ij}$ is single-valued and extends holomorphically at each zero. In particular a zero of $s_{ij}$ has even order.

The inertial positions continue along paths avoiding the discrete zero set by a linear equation. Indeed $q''=-A(t)q$ where
$$
                    (A(t)b)_i=\sum_{j\ne i}m_j(b_i-b_j)/r_{ij}(t)^3 .
$$
Along each continuation the prescribed squared distances are still those of the continued positions by analytic identity. The center stays fixed and the signed angular momentum $L=\sum m_i(q_{i,1}q'_{i,2}-q_{i,2}q'_{i,1})$ stays constant.

If the positions are holomorphic at a proposed distance zero, all cut forces in the two coordinates $z=x+\mathrm i y,\ w=x-\mathrm i y$ are bounded by the acceleration equations, and all coordinate differences are bounded. This contradicts (1) of the force estimate since the sum on the right diverges. This argument does not require $I\ne0$ at the event. It handles the local step under hypothesis 1.

## 2. Local lifting of a regular distance record

Now assume only that the squared distances are holomorphic on a connected domain as above. We prove that **any zero of a squared distance is a zero of $I$**. Suppose instead that $t=0$ is such an event with $I(0)\ne0$, after a shift of time. Choose $a,b$ with $r_{ab}(0)\ne0$. Work on a small sector of a punctured disk reached from the base point.

The centered Gram matrix $K_{ij}=q_i\cdot q_j$ is holomorphic at zero by double centering. Explicitly $K_{ii}=M^{-1}(\sum_j m_j s_{ij}-I)$ and $2K_{ij}=K_{ii}+K_{jj}-s_{ij}$. Resolve all positions along the unit vector $(q_a-q_b)/r_{ab}$ and its positive quarter turn. In this moving orthonormal frame the coordinates $X_i,Y_i$ satisfy
$$
 X_i=(K_{ia}-K_{ib})/r_{ab},\qquad Y_iY_j=K_{ij}-X_iX_j .
$$
All $X_i$ are holomorphic. If all $Y_i$ are zero identically the frame coordinates are holomorphic as well. Otherwise choose a nonzero germ $Y_k$ and take a square root of its holomorphic square. Use the products with $Y_k$ to recover the rest. Each is bounded since its square is holomorphic. Thus either all the $Y_i$ are holomorphic or all are $\sqrt{t}$ times holomorphic functions, allowing zero entries. The products exclude a mixture of different parities.

The angular rate $\omega$ of this frame is
$$
        \omega=\frac{L-\sum_i m_i(X_iY_i'-Y_iX_i')}{I}.
$$
It is holomorphic in the first case and $O(|t|^{-1/2})$ in the second. In the latter case it has a convergent series in $\sqrt t$ starting at exponent at least $-1$ in that variable. Its integral is regular in $\sqrt t$. Solving the frame equation by the complex sine and cosine of that integral gives a bounded frame, holomorphic in $t$ or in $\sqrt t$, respectively. This controls the actual inertial positions, without a global choice of orientation for the entire domain.

If the inertial positions are holomorphic at the event, the preceding cut contradiction applies. In the other case their second derivatives are $O(|t|^{-3/2})$. At zero the frame coordinates all have $Y_i(0)=0$. For any collapsing pair we have $X_i-X_j=O(t)$ since its square vanishes at zero. Moreover
$$
           (Y_i-Y_j)^2=s_{ij}-(X_i-X_j)^2=O(t^2)
$$
by the even order proved above. Both differences are $O(|t|)$, and so are the two inertial coordinate differences on such a pair.

For a cut crossed by at least one collapsing pair, both minimum gaps are $O(|t|)$. Each cut force is at worst $O(|t|^{-3/2})$ by the inertial equations. For any other cut, each crossing summand is bounded directly since the positions are bounded and the crossing lengths stay away from zero. Hence the entire left side of the force estimate is $O(|t|^{-1/2})$. Its right side is at least a positive constant times $|t|^{-1}$. This contradiction proves the local assertion.

In conditions 2 and 3 there can thus be no distance zeros anywhere. The linear equation from Section 1 has entire coefficients and gives entire positions. Indeed continue the solutions along finite paths by successive integrations on disks and apply the monodromy theorem on the simply connected plane.

## 3. Entire motions without collisions

Now $z_i=q_{i,1}+\mathrm i q_{i,2}$ and $w_i=q_{i,1}-\mathrm i q_{i,2}$ are entire. Every pair difference in each list is nowhere zero. For $i\ne1,2$, the ratios
$$
                 \frac{z_i-z_1}{z_2-z_1}
$$
are entire and omit 0 and 1, hence are constant by the little Picard theorem. The same holds for $w$. For two labels there are no ratios to check. Centering then gives $z_i(t)=a(t)z_i(t_0)$ and $w_i(t)=b(t)w_i(t_0)$, with $t_0$ a real regular time and $a,b$ entire and nowhere zero. The ratio $R=r_{12}(t)/r_{12}(t_0)$ has $R^2=ab$ and starts at one. On the real interval $b=\bar a$ and the motion is a fixed configuration dilated by $R$ and rotated by an angle $\theta$.

Write $I_0=I(t_0)$, $U_0=U(t_0)$. Angular momentum and energy on the real interval give
$$
 L=I_0 R^2\theta',\qquad
 (R')^2=\frac{2E}{I_0}+\frac{2U_0}{I_0 R}-\frac{L^2}{I_0^2 R^2}.
$$
The second identity holds over the entire time plane. In particular $|R'|$ is uniformly bounded wherever $|R|\ge1$. On the segment from $t_0$ to any complex time where $|R|>1$, integrate after the last point where $|R|=1$. This gives $|R(t)|\le1+C|t-t_0|$. By Cauchy's estimates $R$ is affine. Being nowhere zero, it must be constant. The first identity gives a constant angular velocity, necessarily nonzero by the virial identity. This proves all three assertions.

The step that uses the generic masses is entirely local, excluding a zero at which the force could hide through cancellation. The global step uses only complex analysis and the real conservation laws. For comparison the [finite exponential type proof](elementary.md) allows arbitrary masses and spatial motion at the cost of a growth condition on the squared distances.
