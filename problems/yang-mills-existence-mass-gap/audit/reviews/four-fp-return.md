# Gauge-average upper bound with adaptive pins

This is an independent extension of the orbit estimates in work/infrared-resume/four-pressure.md, four-tilt.md, four-leaves.md and four-lower.md. Use the lattice, notation and scales of the last two packets. In particular $f(s)=\log(s+\tau)-\tau/(s+\tau)$, $M_C=\max(\Delta_C,\tau)$ by spectral calculus, and $\mathcal T(C)=\operatorname{Tr}(f(\Delta_C)-f(\Delta_0))$. The reference C is arbitrary. A large deterministic interface potential is permitted.

Fix a partition into at most $C_1 V\delta$ leaf boxes. Each box has three sides comparable to $u\le C h$ and a fourth side comparable to $\min(R,u)$. Choose at least one pin per box with at most $C_1 V\delta$ pins in total. Pin choices are fixed before gauge averaging. For a field whose coordinates exist let
$X_e(U)=\log(U_e C_e^{-1})$ in a fixed sufficiently small exponential chart. Let E be any measurable domain on which $\sum_e |X_e|^2\le C_1 V\rho^2$ and each box Q satisfies $\sum_{e:\,e\ {\rm touches}\ Q}|X_e|^2\le a$ for a sufficiently small fixed constant a. A fixed enlargement of the incidence set is also allowed. If the domain initially controls just the links with base in Q, the same proof applies after pinning or imposing one-layer control on entering links as specified below.

For every $\varepsilon>0$, uniformly in U,
\[
 \begin{split}
 &c_G^{-V}(\beta/(2\pi))^{bV/2}\det M_C
   \int {\bf1}_{E}(gU)
       \exp\!\left(-\tfrac\beta2\|d_C^* X(gU)\|^2\right)\,dg\\
 &\hspace{22mm}\le
  \exp\left(\varepsilon\mathcal T(C)
     +C_{\varepsilon,C_1} V(\delta L+\rho^2)\right).
 \end{split} \tag{1}
\]
The same result holds with the Lie projection of $U_e C_e^{-1}-I$ replacing the log in the divergence, keeping the domain defined by logs. The pinned values of the divergence need not be small relative to the others. In (1) the gauge integral is over all gauge vertices.

First condition on the values of g at the pins. Write d for $d_C$ on arrays zero at the pins, $L_C=d^*d$ on the unpinned vertex space and $p$ for the number of pins. The leaf point estimate applied to the norm of a Lie array z gives
\[
 \sum_Q\sup_Q |z|^2\le C\|dz\|^2,\qquad
 L_C\ge c\delta I,\qquad (L_C^{-1})_{vv}\le C .
 \tag{2}
\]
In fact each leaf has at most $C/\delta$ vertices and the last assertion follows from the variational formula for the inverse at one coordinate. All statements hold for every reference C. At every eligible link, writing $S_i\theta=\operatorname{Ad}(C_i)\theta(\cdot+i)$, the derivative of the log along left multiplication of the gauge by $\exp(t\theta)$ is
\[
 (\mathcal D\theta)_e
   =(d\theta)_e-\tfrac12\operatorname{ad}_{X_e}(\theta_v+S_i\theta)
                      +(E_2\theta)_e,\quad
 |(E_2\theta)_e|\le C |X_e|^2(|\theta_v|+|\theta_{v+i}|).
\]
This follows by differentiating
$\log(\exp(t\theta_v)\exp X_e\exp(-tS_i\theta))$.
The projected chord has the same linear-in-X coefficient. Write $\mathcal D=d+E_1+E_2$ with the displayed middle term $E_1$.
The local bound and (2) imply
$\|(\mathcal D-d)\theta\|^2\le C a\|d\theta\|^2$.
For base-only box mass, bound the endpoint value in the neighboring leaf by
$|\theta_{v+i}|\le|\theta_v|+|(d\theta)_e|$. Then the same bound follows from the supremum over the base leaf and $|X_e|^2\le a$. This removes even the need for a halo when all logs exist.

To prove injectivity on the eligible part of each conditional gauge domain, let two representatives with logs X,Y be related by k, identity at the pins. Then
$|k_v-C_e k_{v+i} C_e^{-1}|\le |X_e|+|Y_e|$
up to a fixed constant. The scalar pin estimate on $|k-I|$ gives a uniform $C\sqrt a$ bound on every leaf. Thus $\theta=\log k$ exists at all vertices, vanishes at the pins and $|d\theta|_e\le C(|X_e|+|Y_e|)$. Along $\exp(t\theta)$, $0\le t\le1$, each intermediate log is bounded by $C(|X_e|+|Y_e|)$ by exponential Lipschitz continuity. The derivative estimate just proved is valid throughout that path with a fixed increased constant. Integrating and pairing the difference of the unpinned divergences with $\theta$ gives at least $(1-C\sqrt a)\|d\theta\|^2$. For sufficiently small fixed a the map from unpinned gauge variables to unpinned divergence is therefore injective, with nonsingular differential. The argument requires no path connectedness of E.

Its absolute Jacobian in orthonormal invariant frames is $\det L_C\det(I+P)$ with $P=L_C^{-1/2}d^*(E_1+E_2)L_C^{-1/2}$. Here $\|P\|\le C\sqrt a\le1/2$. By (2), bounded incidence and $\sum|X|^2\le C V\rho^2$, one has $\|P\|_{\rm HS}^2\le C V\rho^2$. Thus the lower estimate of the log determinant costs only $C V\rho^2$ beyond its linear trace. The $E_2$ part of this trace costs at most $C V\rho^2$ by the entrywise bound on $L_C^{-1}$ from (2). For the $E_1$ part, pairing on real unpinned fields gives
$\operatorname{sym}(d^*E_1)=\dot L_C[X]/2$.
Consequently its trace is half the derivative of $\log\det L_C$ along $\exp(tX)C$.

Write $D_C=\log\det L_C-\log\det L_I\ge0$, by the killed walk expansion at the pins. Along any such curve the second derivative of $\log\det L_C$ is at most $C\|X\|^2$ by dropping the nonpositive Hessian term of the log and using (2) on the second derivative of the local Laplacian. Hence the absolute first derivative is at most $C\sqrt{D_C}\|X\|$. By interlacing the pinned principal minor between the two corresponding ordered free-index blocks of $\Delta_C$,
\[
 \big|\log\det L_C-\operatorname{Tr}\log M_C\big|
                       \le C V\delta L .
\]
For the unregularized pinned log use $L_C\ge c\delta I$ and the $C V\delta$ low count. For the clipped log, deleting $bp$ rows and columns changes its trace by at most $C p L$ since its spectral range is contained in $[-CL,C]$. Both bounds hold also at I. The smooth-log replacement costs $C V\tau^2K\le C V\delta L$. Thus $0\le D_C\le\mathcal T(C)+C V\delta L$. Young's inequality gives the pointwise lower Jacobian bound
\[
 \log|\det(d^*\mathcal D)|\ge
      \operatorname{Tr}\log M_C-\varepsilon\mathcal T(C)
           - C_{\varepsilon,C_1} V(\rho^2+\delta L).
\]
Discard the nonnegative pinned part of the divergence norm in the exponential. Change variables to the unpinned divergence and dominate by the full Gaussian integral in $b(V-p)$ variables. The unpinned Haar density in the moving frame is $c_G^{V-p}$. The missing p normalization factors cost $C p L$ in the logarithm. This proves (1), uniformly in the prescribed gauge values at pins. Integrate those values against Haar. If one sums over admissible patterns, an additional factor $\exp(C V\delta L)$ is allowed by the subdivision count of four-leaves.md. No bound on the absolute size of $\mathcal T(C)$ was used. In particular the coefficient of the reference potential is arbitrarily small.

The assumed small local mass may thus be taken on just the outgoing links of each leaf. The proof with touching halos was stated first for consistency with the compression argument. The base-only variant uses only internal edges for bounding $|k-I|$ and the displayed endpoint inequality for angle differences.
