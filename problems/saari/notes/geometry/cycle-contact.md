# A distance curve cannot have only four-edge cycles at infinity

**Proposed theorem.** In the real spatial four-body problem with arbitrary positive masses and constant scalar inertia, a nonconstant algebraic curve of signed distances cannot have four maximal edges at every pole. The argument permits rank changes at ordinary instants. It does not require the positions to be meromorphic in physical time.

The proof uses a global constraint. When the four large edges connect two binaries with different normalized centers, a positive linear combination of the **two signed binary lengths** approaches its limiting value to order at least three. The large lengths have pole order one in the same units. On a complete curve a nonconstant function has equally many zeros and poles counted with multiplicity. There are only three binary partitions. This discrepancy rules out the case of three unambiguous partitions. A pair of equal weights can allow an ambiguity in the frequencies. We deal with that and the other center limit below.

## Set-up

Work on a smooth projective model of the finite extension containing the reduced phase data, as in the [two-zero argument](curve-two.md). A pole means a place where at least one signed length has a pole. A maximal edge attains the largest pole order $m$ at that place. Four such edges have to connect two disjoint pairs. The [cycle calculation](cycles.md) shows that both exceptional lengths are units. Call the partition given by these **bounded** edges the partition of the pole. A varying length must have a pole. If all poles have a single partition, its two lengths have no poles and are constant. At a pole their contribution to the potential would then be the whole potential. This contradicts the other four positive terms on the real orbit.

Use the notation and equations (1)–(6) of the cycle calculation. The binaries are $A=12,B=34$, with vectors $u,v$ and center difference $w$. We use $P=u^2,Q=v^2,W=w^2$ and reduced masses $\mu_A,\mu_B,\mu$. The signed crossing lengths have vectors $w+\alpha_i u+\beta_j v$. Normalize orders by $m$ so that a local coordinate $z$ of order one has actual order $m$. Let $u_*,v_*,w_*$ be the leading terms after multiplication by $z$ in the bounded frame. When $w_*\ne0$ the derivative on scalars can be taken to be $\sigma z\partial_z$ and we write $s=\sigma^2\ne0$. We also use
$$
 L=\mu_A P_0,\quad H=\mu_B Q_0,\quad
 c_{ij}=(zr_{ij})_0^{-1},\quad e_{ij}=m_i m_j c_{ij},\quad C=\sum e_{ij}.
$$
A subscript on a scalar denotes a coefficient. The sum is over crossing edges. Write $\ell_A,\ell_B$ for the two limiting signed binary lengths.

## Different normalized centers

Assume $w_*\ne0$ and take $u_*\ne0$. The formal inertial coordinates of [the cycle calculation](cycles.md) use the bilinear square $2xy+h^2$. The minus, plus and normal components of $u$ have orders $-2,2,\ge2$ respectively. The corresponding orders of $v$ are $-n,n,\ge n$. If $v_*\ne0$ then $n=2$. Otherwise $0<n<2$ is rational by the argument for (2) of [the equal-mass calculation](equal-cycles.md). This part uses only the component orders of the remote forces and the nonzero binary squares. The limiting binary frequencies squared are $-4s,-n^2s$.

### The exponent when $v_*=0$

If $C\ne0$ equations (3)–(4) of [the cycle calculation](cycles.md) force $n=1$. If $C=0$, the leading crossing squares have opposite real phases in the two rows. The signs in each row are opposite and the two masses of the second binary are equal. Here is the extension of the frequency test to arbitrary first-pair masses.

Write $T=u\cdot w,V=v\cdot w,R=u\cdot v,X=T_{-2}$. Assume $n\ne1$ and put $j=1+\min(n,2-n)$. For $n>1$ use
$$
 A=\sum e_{ij}\frac{\beta_j V_{-n}}{\alpha_i X},\quad B=0,
$$
and for $n<1$ use
$$
 A=0,\quad B=\sum e_{ij}\frac{\beta_j R_{-2+n}}{X}.
$$
In sums only, $i,j$ are the endpoint indices. The nonzero amplitude comes from the leading null components, and the two nonzero row contributions differ in phase by a quarter turn up to sign and a positive factor. The forcing table in [the frequency test](equal-cycles.md) holds with $1/2,1/2,1$ replaced by $\mu_A,\mu_B,\mu$ multiplying the respective forces. Indeed the first column-dependent correction in the normalized crossing square is $\beta_j V/(\alpha_i T)$ or $\beta_j R/T$. The common terms cancel. In particular the potential variation is $-(A+B)/2$ and $\mu (w')^2=O(z^4)$. Inertia and potential preclude earlier radial changes because $4\ne n^2$. The three radial coefficients multiplied by their reduced masses and by $s$ are
$$
 \frac{(j-4)(3A+B)}{2j(j^2-4)},\qquad
 \frac{-j(A+B)+2n(A-B)}{j(j^2-n^2)},\qquad
 \frac{A+3B}{2j^2}.
$$
At resonance the numerator of the second is nonzero. Otherwise their sum can vanish only at a rational root of $n^4+2n^3-2n^2+1$ in $(0,1)$ or of $n^4-6n^3+14n^2-24n+21$ in $(1,2)$. Both polynomials are monic with integer coefficients. This proves $n=1$.

For both $n=1,2$ all coefficients have integral orders in $z$. To see this, remove the indicated leading powers in each binary component and leave the bounded center unshifted. The exterior force orders on the three components are at least $1,3,2$ and its normal component is in fact of order at least three after making $w_0$ normal-free by a constant null rotation. All entries of the exterior forcing at a shifted order use only earlier shifted coefficients. For either binary with positive frequency index $p$, divide the minus and plus coefficients by their initial amplitudes. At a positive shifted order $k$ the matrix on these two unknowns is
$$
 \begin{pmatrix}k(k-2p)+b&b\\b&k(k+2p)+b\end{pmatrix},
 \qquad b=3p^2/2 .
$$
This follows by linearizing the inverse cube in the squared length. The determinant is $k^2(k^2-p^2)$. The normal and center factors are $k(k+2p)$ and $k^2$. Induction on the fixed Puiseux lattice kills all fractional terms.

### Which values are fixed by the partition

Set $\kappa_{ij}=m_i m_j/(m_i+m_j)^{1/3}$, $p=\kappa_A$, $q=\kappa_B$, $r=\sqrt[3]{2}>0$, $\alpha=5r/2$, $\beta=2r^2$. The conserved quantity $\mathcal J=U|\mathbf L|^2$ with $\mathbf L$ the angular momentum has the following values.
$$
 \begin{array}{c|l}
 n&\mathcal J\\\hline
 2&(p+q)^3\\
 1&p^3+q^3+\alpha p^2 q+\beta p q^2
 \end{array}                                                     \tag{1}
$$
For $n=1$, $A$ is the faster binary. To check the phases in (7) of [the cycle calculation](cycles.md), put $t=H/L$. For $n=2$ the formula is $p^3(1+t)^3$ with $t^3=(q/p)^3$. A nonreal $t$ gives a nonreal answer unless $|t|=1$, in which case the answer is negative. For $n=1$ the formula divided by $p^3$ is $1+5t/4+t^2/2+t^3/16$ with $t^3=16(q/p)^3$. A nonreal $t$ giving a real answer would have modulus $5/2$ and give $-147/128$. Thus $t>0$. The ratio of the two signed lengths has positive cube and positive square. Their contribution at the pole is $U>0$, so they are both positive. This determines $\ell_A,\ell_B$ uniquely for the ordered frequency choice.

Since $\beta>\alpha>3$, a given partition cannot occur with both rows of (1). In the second row the two orders can coincide only if $p=q$. Call a partition ambiguous if both orders actually occur.

## The contact calculation

For $n=2,1$ respectively define
$$
 g=L(r_A/\ell_A-1)+H(r_B/\ell_B-1),\qquad
 g=2L(r_A/\ell_A-1)+H(r_B/\ell_B-1).                         \tag{2}
$$
In each case **$g=O(z^3)$**. This statement concerns signed lengths. Squared lengths would miss a needed second-order term.

Write $x_k=\mu_A P_k,\ y_k=\mu_B Q_k$, $p_1=x_1/L$, $q_1=y_1/H$, and let $\Phi=\sum m_i m_j/r_{ij}$ be the crossing potential. The minus component of $u$ has relative coefficient $2p_1$ at its first correction, since $(1-4)(u^-)_{\rm rel,1}=-6p_1$. The center plus component is constant through order two and its minus component has derivative $O(z)$. Its normal component has zero limit in the chosen coordinates. In particular $(w')^2=O(z^4)$.

For $n=2$ use $C_A,C_B$ from (4) of [the cycle calculation](cycles.md). We have $C=0,\ s x_1=-C_A,\ s y_1=-C_B$. The relative correction in the minus component of $v$ is $2q_1$. Thus
$$
 \Phi_2=-C_Ap_1-C_Bq_1=s(Lp_1^2+Hq_1^2).
$$
The center equation gives $4s\mu W_2=-\Phi_2$, because $2w\cdot(w+\alpha_i u+\beta_j v)=r_{ij}^2+O(1)$. Hence $x_2+y_2=(Lp_1^2+Hq_1^2)/4$. Expansion of the two square roots gives (2) through order two.

For $n=1$ we have $s x_1=-C,\ s y_1=2C$. Define
$$
 A=\sum e_{ij}\frac{\beta_j V_{-1}}{\alpha_i X},\qquad
 B=\sum e_{ij}\frac{\beta_j R_{-1}}{X}.
$$
For each edge the first relative correction of its squared length is $2p_1$ plus the two fractions appearing here. Direct substitution in the forces (1) of [the cycle calculation](cycles.md) gives
$$
\begin{array}{c|rr}
 & [z] & [z^2]\\\hline
 T_A=\mu_A u\cdot F_A &-C/2&p_1 C/2+(3A+B)/4\\
 \mu_A u'\cdot F_A/\sigma & C & -2[T_A]_2-p_1 C\\
 \mu_B v\cdot F_B &0&-(A+B)/2\\
 \mu_B v'\cdot F_B/\sigma &0&(A-B)/2\\
 \mu w\cdot w'' &-C/2&p_1 C/2+(A+3B)/4
\end{array}                                                      \tag{3}
$$
For example the numerator of $u\cdot(w+\alpha_i u+\beta_j v)$ has relative correction $2p_1+\beta_j R_{-1}/X$. In the velocity row the first correction of the minus component has derivative multiplier $-1$ instead of $-2$. These give the first two entries in the last column.

The fast radial equation, multiplied by $\mu_A/\sigma$, has left side $6s L p_1^2=-6p_1 C$ at order two, since its indicial factor vanishes there. Its right side is $-6p_1 C-3A-B$. Therefore $3A+B=0$. The other two equations now give
$$
 y_2=2A/s-y_1^2/(4H),\qquad
 \mu W_2=(p_1C-4A)/(4s).
$$
By inertia,
$$
 x_2+y_2/2=x_1^2/(4L)+y_1^2/(8H).
$$
This is precisely the cancellation of the second coefficient of the second function in (2). The first has already vanished by $2x_1+y_1=0$. No assumption on whether $C$ vanishes was necessary.

## Counting poles with different normalized centers

First suppose all poles have $w_*\ne0$. At a pole of a different partition the two lengths in (2) both have poles, and their leading ratio cannot be real. For $n=1$ at that other pole the squares come from opposite rows. For $n=2$ the leading squares are proportional to $\alpha_i X+\beta_j Y$ with $X,Y\ne0$. If two diagonally opposed squares have positive real ratio, then $Y/X$ is real. Indeed this is a real fractional linear function, and in the proportional case its constant ratio is negative. After common rescaling, the four squares are then real with both signs, since their mass-weighted sum vanishes. Cancellation $C=0$ requires at least two of each sign. But a two-by-two array of row plus column values cannot have both positive entries on a diagonal and the two negative ones off it, because its diagonal sums agree. This proves the assertion and shows that the functions used in (2) cannot vanish identically when a second partition occurs.

Let $N$ be the sum of the pole multiplicities $m$ over all poles. Write $N_i$ for the part from partition $i$. With a unique frequency choice, $g$ has zeros of total order at least $3N_i$ and poles of total order at most $N-N_i$. Thus $N_i\le N/4$. For an ambiguous partition apply this estimate to each of the two functions. Each is bounded on its entire partition, so $3N_i\le2(N-N_i)$, or $N_i\le2N/5$. With at most one ambiguity the three upper bounds sum to at most $9N/10$, impossible.

Two ambiguities force, up to relabeling, masses $a,a,b,b$. Indeed $\kappa(x,y)=xy/(x+y)^{1/3}$ increases strictly in each positive argument. With $\kappa_{12}=\kappa_{34}$ and $\kappa_{13}=\kappa_{24}$, either strict ordering of $m_2,m_3$ gives opposite strict comparisons of these equal quantities. Hence $m_2=m_3$ and then $m_1=m_4$.

The same mass form is forced by **any** pole with $w_*=0$, by the diagonal cancellation in [the cycle calculation](cycles.md). We finish both exceptional situations next.

## Coinciding normalized centers

We need the following extension of [the equal-mass center calculation](equal-cycles.md). If both pairs are internally equal, even with different masses from pair to pair, at a pole with $w_*=0$ the center $w$ is bounded in the original moving frame, and the two limiting frequency squares agree. Consequently the signed sum of each pair of opposite edges is bounded there.

Here are details of the extension. At $w_*=0$ the crossing squares have the same formulas in $P,Q,W,R,T,V$ as in the equal-mass case, because both offsets are half-lengths. The four crossing terms now have common numerator $ab$, and their leading signed reciprocals cancel within each diagonal. For $\sigma=0$ the leading skew matrix has nonzero opposite eigenvalues on the two null lines, so the frequency squares agree. A pole of $w$ would have leading term on its nonisotropic axis, contrary to bounded $W$. For $\sigma\ne0$ write $j=-1+q,\ k=-1-q$ in the notation of that calculation. If $q=0$, the leading skew matrix is zero. The center equation $w''=O(z^2)$ again implies bounded $w$ and the frequencies agree.

Suppose $q\ne0$. To spell out the changes to the equal-mass proof, take $f,g$ in its (5) from the potential with numerator $ab$. For the velocity bound, $w\cdot w''=\mu^{-1}w\cdot\partial_w\Phi$ and all order estimates there are unchanged. In its (6) the possible resonant term $2C'$ with $C=u\cdot w'$ is unchanged. The terms $u\cdot w''$ and $w\cdot F_u$ remain $O(z)$. Thus $w'=O(z^2)$. In the first homogeneous mixed-product test replace $P_n/2,Q_n/2,W_n$ by $\mu_A P_n,\mu_B Q_n,\mu W_n$. The right sides are unchanged because the three equations, multiplied by these respective masses, have exterior forces $\partial_u\Phi,\partial_v\Phi,\partial_w\Phi$. This gives the same impossible rational-root or sign tests when the minimum mixed-product order is below one. For the forced products at order one divide $C_1,D_1,T_1,V_1$ there by $\mu$ and take $S_*=fg R_*/(\mu\sigma^2)$. In particular $\mu((w')^2)_4=2\mu C_1D_1/R_*$ with the new values. The three fourth-order quotients with the same mass replacements are unchanged. Their sum forces
$$
                    q^2=-2\pm i\sqrt{31}.
$$
These scalar eliminations can be replayed in [check_scalar.py](check_scalar.py).

To exclude this with unequal pair masses, interchange the two pairs so $\operatorname{Re}q>0$. The axial projection argument at the end of the same calculation gives
$$
 |\mathbf L|^2=-\sigma^2(jL-kH)^2,\qquad U=-\sigma^2(j^2 L+k^2 H).
$$
In detail, a constant vector in the moving frame at a nonzero rational order would require that order to be $\pm q$, impossible. The limiting angular vector is axial. Its plane contributions are obtained by projecting $u',v'$ onto $u,v$ and differentiating $P,Q$. The center term tends to zero by the velocity bound. This also holds for zero angular momentum.

Put $b_0=\kappa_B/\kappa_A>0$ and choose $x$ with $x^3=j/k,\ H/L=b_0 x^4$. The latter assignment is possible by cubing it, and the cube-root choices permute the three possible values of $x^4$. Then
$$
 \frac{\mathcal J}{\kappa_A^3}
      =(1+b_0/x^2)(1-b_0 x)^2 .
$$
Write $x=R e^{i\theta},\ c=\cos\theta,\ D=R^3=|j/k|$. Here $0<D<\sqrt{3}/2$ because
$D^2=(1+|q|^2-2\operatorname{Re}q)/(1+|q|^2+2\operatorname{Re}q)$,
$|q|^2=\sqrt{35}<6$ and $\operatorname{Re}q>1$. Also $\sin\theta\ne0$ and $\cos(3\theta)<0$ since $j/k$ is nonreal with negative real part. The vanishing imaginary part requires
$$
 b_0 R=\frac{D+c}{1+Dc}.
$$
The real part then becomes
$$
 \frac{c(c-1)(c+1)(D^2+2Dc+1)^2}{D(1+Dc)^3}.
$$
Nonnegativity and $b_0>0$ require $-D<c\le0$. This gives $\cos(3\theta)=4c^3-3c\ge0$, a contradiction.

Finally $w$ bounded implies that two diagonally opposite crossing squares differ by $O(z^{-1})$. Their signed lengths have opposite leading terms, so the signed sum is bounded. The two exceptional lengths are already units.

## The masses $a,a,b,b$

If $a=b$ the [equal-mass proof](equal-cycles.md) already suffices. Alternatively the exceptional calculation below applies at mass ratio one, excluding every different-center mixed pole. For two internally equal pairs a different-center pole with $n=2$ is impossible. Indeed the four leading crossing squares are proportional to $\pm X\pm Y$ with $XY\ne0$. Pairing opposite squares in $C=0$ requires $(X+Y)/(X-Y)=\pm1$, which is impossible. If only coinciding centers remain, the three constant signed sums give the final contradiction in the equal-mass proof.

Assume $a>b$. Write $D$ for the partition $(a,a)\mid(b,b)$ and $F,G$ for the other two. Poles with coinciding centers can only belong to $D$. We need at least two partitions, so one of $F,G$ occurs. They have the same $\mathcal J$ values for the same frequency row in (1).

At a different-center pole of $D$ we must have $n=1$ by the preceding opposite-square argument. Moreover
$$
 \kappa_{aa}+\kappa_{bb}>2\kappa_{ab}
$$
by the arithmetic-geometric mean inequality, since $(\sqrt{\kappa_{aa}\kappa_{bb}}/\kappa_{ab})^3=(a+b)/(2\sqrt{ab})>1$. Its value of $\mathcal J$ is consequently greater than the first-row value at $F,G$. The second-row equality is excluded by [the two-pair calculation](cycle-tie.md). Thus **all** poles of $D$ have coinciding centers.

If the first row of (1) holds at $F$ or $G$, it is the only frequency choice for both. At either partition its two exceptional lengths have equal limits and equal reduced masses. Thus (2) is a positive scalar times their signed sum minus a constant. It is bounded on $D$ by the preceding section and cannot vanish identically. On the real orbit the two positive reciprocal terms contribute strictly less than $U$, whereas at the partition they contribute $U$ with equal lengths. The arithmetic-harmonic mean inequality gives the strict sign. Counting now gives $3N_F\le N_G,\ 3N_G\le N_F$, impossible.

For the second row both lengths at a given partition have the same mass product $ab$ and the same reduced mass. The two positive limits have a fixed sum $S$, independent of the order of the frequencies. Set
$$
 h_F=r_{12}+r_{34}-S,\qquad h_G=r_{14}+r_{23}-S,
$$
where $m_1=m_3=a,\ m_2=m_4=b$. Both functions are bounded at $D$. At an $F$ pole, $h_F$ vanishes to order at least one and $h_G$ has a simple pole in normalized units, and conversely at $G$. The vanishing order is exactly one by (3)–(4) of [the cycle calculation](cycles.md), since $a\ne b$ implies $C\ne0$ and the ratio of slow to fast limiting length is $\sqrt[3]{4}\ne2$. Thus $h_F h_G$ is a nonzero constant and it is real on the physical orbit.

Choose a pole of $F$ after suitable relabeling, with 12 the fast pair. Take $X=1$ by scaling $z$ and write $x=a/b>1$, $c_0=(2\alpha_1)^{-1/2}>0$. The signed leading reciprocals in rows 1 and 2 are $c_0\epsilon_{1j}$ and $ic_0\epsilon_{2j}/\sqrt x$, respectively, with signs $\epsilon_{ij}=\pm1$. The leading coefficient of $h_F$ is a nonzero real multiple of $C$, and that of $h_G$ is $(\epsilon_{14}-i\sqrt{x}\epsilon_{23})/c_0$. For their product to be real we need
$$
 (x\epsilon_{23}+\epsilon_{24})\epsilon_{14}
       =x^2(x\epsilon_{13}+\epsilon_{14})\epsilon_{23}.
$$
Taking absolute values forces opposite signs in the heavy row and equal signs in the light row. This sign rule holds at every pole of $F,G$, including when the fast pair is the other one.

Consequently
$$
 Z=r_{12}+r_{34}+r_{14}+r_{23}+r_{13}-r_{24}
$$
is bounded everywhere. Indeed $13,24$ are the heavy and light edges of $D$, and at the other poles the row rule cancels the leading coefficients. The expansions use integer powers. Thus $Z$ is a real constant. At our chosen pole, set $V=V_{-1}, R=R_{-1}$ just for this paragraph. We have $VR=Q_0/2>0$ from the null components and $X=1$. In $3A+B=0$ of (3) the light row makes no contribution since $\sum_{j=3,4}m_j\beta_j=0$. The heavy row gives $3V/\alpha_1+R=0$, so $V$ is purely imaginary and nonzero. In the constant term of $Z$, the common relative correction $2p_1$ to each crossing square cancels within each row. The remaining heavy-row contribution is
$$
    \frac{\epsilon_{13}}{2c_0}(\beta_3-\beta_4)(V/\alpha_1+R),
$$
purely imaginary and nonzero. The light-row contribution is real, since its leading lengths are imaginary and both $V,R$ are imaginary. The two bounded lengths have positive limits. This contradicts reality of $Z$ and completes the proof.

## Replay and scope

[check_cycle_contact.py](check_cycle_contact.py) checks the order-two identities, the angular simplification and the exceptional sign pattern. The only large calculation is the [two-pair test](cycle-tie.md). All arguments here assume that **every** pole has four maximal lengths. A curve with a three-edge star of maximal lengths can have additional poles of the functions (2). Counting them requires separate information.
