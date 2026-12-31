# Two tight binaries, including equal limiting frequencies

Take the two-pair alternative of [the compactness argument](compactness.md). Denote the binary vectors by $x_i$, the binary masses by $B_i$, reduced masses by $\mu_i$ and mass products by $w_i=\mu_i B_i$ for $i=1,2$. The exterior interaction $W(R,x_1,x_2)$ is the sum of the four positive crossing terms. As a function of the offsets it has no term of degree one in either binary separately, even with the other fixed. This follows from the center-of-mass choice. In particular $\partial_{x_i} W=O(|x_i|)$.

Use $\epsilon=1/U$ and fast time $s=t/\epsilon^{3/2}$, translating any interior instant to zero. A prime in the first calculation means $d/ds$. For a pair of size comparable to $\epsilon$, put $X_i=x_i/\epsilon$. Its equation is
$$
 X_i''=-B_i X_i/|X_i|^3+\mu_i^{-1}\partial_{X_i}(\epsilon W).
$$
The normalized potential is $1=\sum w_i/|X_i|+\epsilon W$. Initial $X_i'$ are bounded. At least one pair has size comparable to $\epsilon$ after taking a subsequence.

## Limiting circles

If both sizes are comparable, the limiting orbits are independent Kepler motions with constant positive weighted sum of reciprocal radii. They continue for all real fast time since each radius is bounded below and the two separate energies bound the speeds. A nonelliptic motion escapes to infinity in forward time by the Kepler radial energy equation. Both cannot escape. If just one escapes, the other, being periodic, would have a reciprocal radius with a limit and hence constant, which is incompatible with the escaping term.

Two elliptic motions with a constant weighted sum of reciprocal radii are both circular. To see this, the time series of $1/r$ for an eccentric ellipse has coefficient $a^{-1}J_k(ke)\exp(ik\phi)$ at frequency $k n$, for mean motion $n$, semimajor axis $a$, eccentricity $e$ and mean anomaly phase $\phi$. The coefficients $J_k(ke)$ are strictly positive for $0<e<1$, as shown from the series and Bessel equation in [the Kepler calculation](../../checks/jets/dominant-primary.md). Distinct fundamental frequencies cannot cancel the slowest eccentric fundamental. Equal frequencies cannot cancel both the first and second harmonics with positive weights, since cancellation of the first requires opposite phases. This proves the claim.

If the second size $L=|x_2(0)|$ is much larger than $\epsilon$, write $\eta=\epsilon/L$, $Y=x_2/L$, $Z=\sqrt\epsilon\,\dot x_2$. Then
$$
 Y'=\eta Z,\qquad Z'=-B_2\eta^2Y/|Y|^3+\epsilon^2\mu_2^{-1}\partial_{x_2}W.
$$
All variables stay regular on a short fast interval, with $|Y(0)|=1$. The second potential contribution is $\eta w_2/|Y|$ and tends to zero. Thus the first binary has a circular limit. In both cases the exterior center displacement has bounded initial slow velocity and fast acceleration $O(\epsilon^3)$.

## Leading frequencies when the two circles differ

Use an analytic arc with the same limiting data as justified in [the common setup](compactness.md). The equations above are regular including the $\eta,L\to0$ case. A slow variable has polynomial coefficients in fast time to any order for which its forcing has only polynomial coefficients. A fixed nonzero frequency can therefore be tested independently of these polynomials on an arbitrarily short fast interval.

Consider first two comparable sizes with unequal limiting frequencies $\omega_i$. Up to orders strictly below three in $\epsilon$, each binary is its free Kepler motion with the actual initial conditions. The first exterior term depending on an inner variable has order three. For a free Kepler motion near a circle use its semimajor axis and the two Cartesian eccentricity components in its orbital plane, in an orthonormal frame with first direction the initial radius. Everything here is analytic in a fractional power of $\epsilon$: axes are chosen from the initial radius and normal, eccentricity is the norm of the eccentricity vector and the periapsis direction extends along the arc by factoring its first nonzero power. A circle identically on the arc may be given any analytic phase origin. Mean anomalies are measured so that the position at the initial instant agrees with the data.

If either eccentricity first appears at an order below three, take the earliest such order among the two. Only the first harmonic of each eccentric reciprocal radius can appear there, since $J_k(ke)$ starts in degree $k$ and the circular reciprocal radius is constant. Frequency detuning contributes no nonconstant term in a reciprocal radius before eccentricity. Different first harmonics cannot cancel. Thus both eccentricities are of order at least three. For the unequal-size case, $Y,Z$ have polynomial coefficients through order three: $Y(0)$ is nonzero and dependence of $\partial_{x_2}W$ on the fast first binary begins at degree two in $x_1$. The same first-harmonic argument gives the fast binary eccentricity of order at least three, regardless of the relative orders of $\eta$ and $L$.

Take the fastest circle. At order three the frequency twice its own has only its exterior quadrupole and the forced response to it. The second binary, if comparable, has only its own first and second harmonics at this order, since the exterior term of degree two is a sum of individual quadrupoles. In the hierarchy the limiting exterior mass is the whole second binary. In both cases the single-binary response calculation below multiplies the quadrupole by $1+4/3$. Its coefficient is a nonzero mass factor times the square of the complex projection of $R$ onto the fast orbital plane. Thus $R$ lies on that circle’s normal.

## Equal leading frequencies

Suppose both have limiting frequency $\omega$. Rescale fast time by $\tau=\omega s$, and, separately in each orbital plane, use a frame rotating at unit speed. With orthogonal embeddings $E_i=E_i(u)$ analytic in the selected arc parameter and fixed in fast time, carrying the first two axes to the initial radius and its oriented tangent, write
$$
 X_i=\ell_i E_i R_\tau z_i,\qquad
 \ell_i=(B_{i,*}/\omega^2)^{1/3}.
$$
Here $B_{i,*}$ is the limiting mass, $R_\tau$ turns the first two axes by $\tau$, and $z_i=e_1$ at order zero. Use the actual initial radius and oriented tangent at each parameter value. Their limiting cross product is nonzero. All orientations are frozen in fast time except the explicit turn.

Each eccentricity has order at least $3/2$. Otherwise at their first order $p<3/2$, cancellation of the common fundamental requires two nonzero leading eccentricity coefficients with opposite phases. At order $2p$ the second harmonic of the two free reciprocal radii then adds with the same phase, with strictly positive scalar multipliers from $J_2(2e)=e^2/2+O(e^4)$. This is impossible below order three. The same reasoning covers detuning of frequencies on the arc: expanding a varying exponential changes polynomial factors at later orders, never the leading coefficient of its first harmonic of a specified index.

We give the frequency count for all higher orders. Bandwidth means the maximum absolute integer frequency in a coefficient allowing polynomial factors in $\tau$.

1. Below order three in the rotating frame all coefficients of $z_i$ are polynomial, except for frequencies $\pm1$ allowed from order $3/2$ on. Indeed to first order in eccentricity the inertial complex position has frequencies $0,1,2$ with mean motion as unit. This follows from $u=M+e\sin M+O(e^2)$ in the usual ellipse parametrization $(\cos u-e,\sqrt{1-e^2}\sin u)$. Removing the turn leaves at most one. Pure detuning of a circle gives only polynomials in this frame, and second powers of eccentricity have order at least three.
2. At order $j\ge3$ the bandwidth of either $z_i$ is at most $j-1$. The linearization is the three constant-coefficient equations on page 13 of the paper, with homogeneous frequencies $0,\pm1$. The internal force is analytic in the rotating coordinates. Every positive-bandwidth substitution costs at least $1/2$ more order than bandwidth, and below three that small difference requires frequency one and order at least $3/2$. Positive-order terms of bandwidth zero may have arbitrarily small order. Such terms change no frequency. In a nonlinear product of total order $j\ge3$, one positive-frequency factor with bandwidth one is already below $j-1$. If there are at least two positive-bandwidth factors they cost together at least one more order than bandwidth. Equality from two half-order differences is possible only at $j=3$. A factor of order at least three costs at least one, with strict inequality in the product whenever any other positive-order factor is present. Changes of constant masses have zero bandwidth.
3. The exterior center displacement has polynomial leading data and fast acceleration $\epsilon^3$ times a function analytic in $R,\epsilon X_i$. Its coefficient of order $j\ge3$ has bandwidth at most $j-3$, by the same addition rule. Each homogeneous term of degree $k$ in the interaction $\epsilon W$ has prefactor $\epsilon^{k+1}$ and up to $k$ frequencies from the two rotations. This also holds after taking its gradient in $z_i$. Any positive-order substitution wastes a strictly positive amount of order compared with its bandwidth. These observations prove the simultaneous induction on the discrete fractional orders.

In particular for $k\ge3$ the frequency $+k$ at order $k+1$ can come only from the degree-$k$ interaction evaluated on the unperturbed circles and its linear response. A nonlinear product has strict deficit at this order. There is no homogeneous resonance. Let $p_k$ be that interaction coefficient. For circle $i$ let $A_i,B_i'$ be the corresponding radial and tangential coefficients of the gradient with respect to $z_i$, before the response factor. Homogeneity and differentiation in the common angle give $\sum A_i=k p_k$ and $\sum B_i'=ik p_k$. The forcing factor in its dimensionless rotating equation is
$$
 (\mu_i\omega^2\ell_i^2)^{-1}=\ell_i/w_i
$$
with limiting masses. The radial and tangential equations are $X''-2Y'-3X=F_1$, $Y''+2X'=F_2$. Consequently its radial response at frequency $k$ is $(\ell_i/w_i)(A_i+2B_i'/(ik))/(1-k^2)$. The reciprocal potential multiplies this by $-w_i/\ell_i$. The total coefficient, including the interaction, is
$$
 \left(1+\frac{k+2}{k^2-1}\right)p_k.
$$
This calculation also proves the earlier single-frequency claim with $k=2$ when the eccentricities have order at least three.

All $p_k$ for $k\ge3$ must vanish. Write each limiting circular displacement as $b_i e^{i\tau}+\bar b_i e^{-i\tau}$. For each of the four crossing edges let $D_{ab}$ be its corresponding $+1$ coefficient in the unscaled offset from $R$. This is a real linear combination of $b_1,b_2$ with the binary center multipliers. The dot product is complex bilinear here, so the square of a complex vector is its dot product with itself without conjugation. The generating function for the highest frequencies is the germ
$$
 \sum_{a,b}\frac{m_a m_b}
  {\sqrt{R^2+2(R\cdot D_{ab})z+D_{ab}^2z^2}}.
$$
Indeed in every homogeneous term of degree $k$ the frequency $+k$ requires taking all $+1$ components. The expression must be polynomial of degree at most two. Continue it along a ray to infinity avoiding all denominator zeros. There it is bounded, hence constant. Nonconstant radicands would lose their strictly positive contributions at zero, which is impossible. All radicands are constant. In particular $R\cdot D_{ab}=0$ for all four edges. Subtract two such equations changing one label at a time to obtain $R\cdot b_i=0$ for each binary. Thus $R$ is axial for both.

A finite number of harmonics suffices for this last argument. Put $Q_i=R^2+2(R\cdot D_i)z+D_i^2z^2$ for the four radicands and $a_i>0$ for their weights. Let $P$ be the quadratic Taylor polynomial of $F=\sum_i a_i/\sqrt{Q_i}$. Then
$$
  \left(\prod_i Q_i^8\right)
  \prod_{\sigma\in\{\pm1\}^4}\left(P-\sum_i\sigma_i a_i/\sqrt{Q_i}\right)
$$
is a polynomial of degree at most 96. Sign invariance removes odd powers of each radical and the prefactor clears denominators. All factors at zero except the one with all signs positive are nonzero. If $p_3,\ldots,p_{96}$ vanish, this polynomial has order at least 97 and hence vanishes identically. Thus $F=P$. This bound concerns the limiting interaction, with the other arguments unchanged.

## Passing back to slow time

At each interior instant the limiting exterior displacement is parallel to at least one of finitely many fixed lines. To see why the lines are fixed, use
$$
 E_i=\epsilon(\mu_i|\dot x_i|^2/2-w_i/|x_i|).
$$
Its slow derivative is bounded by $C\sqrt\epsilon |x_i|$ by cancellation of the internal force. Along a subsequence both energies have constant uniform limits on the common interval. Any binary comparable to $\epsilon$ at any chosen instant has strictly negative limiting energy there by the limiting circle result. Hence it has size $O(\epsilon)$ on the whole interval. Its angular momentum per unit reduced mass divided by $\sqrt\epsilon$ has nonzero limiting magnitude and derivative $O(\epsilon^{3/2})$ by the tidal estimate. Pass to a subsequence once for these at most two normals. Applying the necessary condition at each interior instant, with further subsequences for the remaining data as needed, gives the claim. The limiting outer circle cannot lie in a union of two lines. This excludes the two-pair alternative.
