# Three vanishing spokes are impossible for arbitrary positive masses

**Proposed theorem.** In the spatial four-body problem with arbitrary positive masses and constant inertia, no component of a two-dimensional signed distance closure at infinity can have three generic homogeneous zero lengths sharing a vertex. This gives a different approach to the [generic velocity test](surface-star.md). Only the reduction to the leading equations is used from that argument.

The strategy is to treat four null vectors symmetrically. The fourth one represents a center of mass and carries a negative coefficient in the relative kinetic energy. It introduces no negative physical mass. The leading angular momentum is a nonzero null vector. Choosing it as the point at infinity of the null conic converts the leading equations into a differential equation for four points of a line. There will be a second algebraic curve in this proof, the one recording how these points vary **on the first divisor**.

## The leading problem

Label the common vertex 0, let the masses be $m_0,m_1,m_2,m_3>0$, and put $M=\sum m_i$. We use the divisorial time and valuation from [the two-zero argument](two-zeros.md), with one independent residue parameter. Write $z$ for a reciprocal maximal length, $h=z^\gamma$, $\gamma\ge0$, for the time multiplier, and primes for differentiation in the rescaled time with these initial scales frozen. The scaled spoke vectors $z(q_i-q_0)$ have initial leading Gram matrix with diagonal zero and three nonzero off-diagonal entries. They satisfy only the weighted inertia relation projectively at the generic point. Indeed squaring the signed projective lengths is finite and their image must be the entire line cut out by inertia in the other three squares. The Gram determinant, twice the product of the three entries, is nonzero.

Put $W_i=m_i[z(q_i-q_0)]_0$ for $i=1,2,3$, where the subscript denotes the whole leading Taylor series, and define
$$
 W_0=-\sum_{i=1}^3 W_i,\qquad \mu_0=-M,\quad\mu_i=m_i\ (1\le i\le3).
$$
All four $W_i$ are null, including $W_0$ by zero leading inertia. Any three are independent. Their pairings on opposite edges agree. Denote the Gram matrix of all four by $G$. Put $f_i=[h^2/r_{0i}^3]_0$ for $i\ge1$ and $f_0=0$. Each scaled force coefficient is bounded since the limiting three columns are independent. Directly from Newton's equations,
$$
 W_i''=-m_0 f_i W_i-\mu_i\sum_{j=0}^3 f_j W_j,\qquad
 \sum_i\frac{W_i'^2}{\mu_i}=0,\qquad
 J=\sum_i\frac{W_i\times W_i'}{\mu_i},\quad J'=0,\quad J^2=0 .       \tag{1}
$$
These are the spoke equations, twice kinetic energy and angular momentum in relative coordinates. The last two squared invariants use factors $h^2z^2$ and $h^2z^4$ on the physical constants. The crosses and squares are complex bilinear.

Some $f_i$ is nonzero. Otherwise the three vectors on the spokes are affine null lines and therefore fixed null vectors times affine factors, initially one. Zero inertia gives a relation of the three reciprocals of these factors with constant nonzero coefficients. Separation at their distinct zeros forces all factors equal. The derivation on the residue field vanishes since the projective ratios are stationary. If $\gamma>0$, the leading second derivative of any position is then $(S-\sigma)(S-(1+\gamma)\sigma)$ applied to that vector, where $S=(h\Omega)_0$ is the skew frame coefficient and $\sigma=(h\partial z/z)_0$ with $\partial$ physical differentiation. This is the product rule of [the frame calculation](curve-two.md). The operator cannot vanish on a basis unless $\sigma=S=0$, contradicting time normalization. If $\gamma=0$, the fixed nonzero potential requires some nonzero $f_i$.

Define scalars $w_i$ by
$$
        W_i\times W_i'=\mu_i w_i W_i .
$$
They exist since $W_i$ is null and $W_i'$ is perpendicular to it. Taking a second cross product, and twice differentiating the null squares in (1), gives
$$
   W_i'^2=-\mu_i^2 w_i^2,\qquad
   \sum_i\mu_i w_i^2=0,\qquad G f=(-\mu_i w_i^2)_i,\qquad
                            J=\sum_i w_i W_i .                    \tag{2}
$$
If $J=0$ all $w_i$ are equal because the only dependence is $\sum W_i=0$. Then $\sum\mu_i=-m_0\ne0$ gives $w_i=0$ and (2) gives $f_i=0$ by $f_0=0$. Thus $J$ is a nonzero null vector.

## The projective shape moves

Suppose all leading projective ratios were stationary. The derivation $h\partial$ kills residues, because these ratios generate a subfield of finite index in the residue field. The initial leading second derivative is given by the operator above. On the scaled angular momentum, the product rule and physical angular conservation give $S J=(2+\gamma)\sigma J$. This uses $z^2h$ as the initial scaling of the angular vector.

If $\sigma=0$, a nonzero skew $S$ killing a nonzero null vector is cross product by a null vector. Thus $S^2$ is nilpotent of rank one. For the three positive columns of the matrix $W$ write $DW=-WF$ with $F=\operatorname{diag}(f_i)(m_0\mathrm{Id}+\mathbf1 m^{\mathsf T})$, where $m=(m_1,m_2,m_3)^{\mathsf T}$. The second factor is invertible, so $F$ has rank equal to the number of active coefficients. With one active coefficient its trace is $(m_0+m_i)f_i\ne0$. The required nilpotent operator is therefore impossible. A zero $S$ is impossible too.

If $\sigma\ne0$, $S$ has distinct eigenvalues $0,\pm(2+\gamma)\sigma$. The second-derivative operator has a two-dimensional eigenspace at $(1+\gamma)\sigma^2$ and a simple eigenvalue $(3+\gamma)(3+2\gamma)\sigma^2$. It is invertible. All $f_i$, $i=1,2,3$, are active and must be equal. Indeed the force matrix minus its repeated eigenvalue has rank one and its off-diagonal entries come from an outer product with every entry nonzero. Each of the three diagonal entries of a rank-one matrix is determined by the off-diagonal entries through a two-by-two minor. Hence the diagonal part $m_0\operatorname{diag}(f_i)$ must itself be scalar.

Write $T=m_1+m_2+m_3$. Then $W_0$ belongs to the simple eigenspace, the null eigenline of $S$ opposite $J$, and $W_i+(m_i/T)W_0$ belongs to the repeated eigenspace. This plane is spanned by $J$ and a unit axis $n$ of $S$. Write
$$
        W_i/m_i=-W_0/T+p_i J+d_i n .
$$
The null equations give $2p_i J\cdot W_0=T d_i^2$. Summing the decomposition gives $\sum m_i d_i=\sum m_i d_i^2=0$. These two relations allow only finitely many projective triples since the quadratic form is positive definite on the real centered plane. But the three outer squares are $(d_i-d_j)^2$, contrary to their varying projective ratio on the divisor. This proves nonstationarity.

## A line coordinate from the angular vector

After a fixed complex rotation choose
$$
       n(s)=(1-s^2,i(1+s^2),2s),\qquad n_\infty=(-1,i,0),
            \qquad J=\ell n_\infty,\quad \ell\ne0 .
$$
Here $i$ inside a vector denotes the imaginary unit. No $W_j$ lies identically on the line of $J$. If it did, $w_j=0$ and all other $w_i$ would agree by (2). Their signed mass sum is nonzero, again forcing every $w_i=0$. Use a generic point, where all four are finite and distinct on the conic. The relations $n(s)\cdot n(t)=-2(s-t)^2$ and $n(s)\times n'(s)=2i n(s)$ give a convenient representation. For $\Pi(Z)=\prod_{j=0}^3(Z-\zeta_j)$ one has
$$
 W_j=\frac{H}{\Pi'(\zeta_j)} n(\zeta_j),\qquad
 w_j=B+\frac{\ell}{H}\zeta_j,\qquad
 \zeta_j'=\frac{\mu_j w_j \Pi'(\zeta_j)}{2iH}.                    \tag{3}
$$
In $\Pi'$ the derivative is polynomial differentiation. The first identity follows from $\sum W_j=0$ by the interpolation identities $\sum \zeta_j^d/\Pi'(\zeta_j)=0$ for $d=0,1,2$, and the same sum is one at $d=3$. The second is then exactly $J=\sum w_i W_i$, and the third follows by the cross product.

In any labeling $i,j,k,l$ normalize the affine coordinates by
$$
  \zeta_s=\zeta_k+\Delta z_s,\qquad
  (z_i,z_j,z_k,z_l)=(x,y,0,1),\qquad
  w_s=\rho(b+z_s),\qquad \rho=\ell\Delta/H .
$$
These $z_s$ are local line coordinates, distinct from the original small parameter $z$. Write $P_s=\prod_{a\ne s}(z_s-z_a)$ and set
$$
 V_s=\mu_s(b+z_s)P_s,\qquad \Sigma=\sum_s\mu_s(b+z_s),\quad
 L=H/\Delta^2,\qquad K=\rho/(2iL).
$$
It follows from (3) that $\Delta'/\Delta=K(V_l-V_k)$, $x'=K[V_i-(1-x)V_k-xV_l]$, and likewise for $y$. Using $\sum_s\mu_s(b+z_s)^2=0$ from (2) simplifies these to
$$
 \begin{split}
 x'&=K\Sigma x(1-x)(b+y),\qquad
 y'=K\Sigma y(1-y)(b+x),\\
 (x-y)'&=K\Sigma(x-y)[b(1-x-y)-xy].                            \tag{4}
 \end{split}
$$
In fact $V_i-(1-x)V_k-xV_l=x(1-x)[\Sigma(b+y)-\sum_s\mu_s(b+z_s)^2]$. In particular $\Sigma$ is not identically zero by nonstationarity.

The projective tuple $[w_0:w_1:w_2:w_3]$ belongs to an algebraic curve. Each ratio is represented on the initial divisor by ratios of oriented triple products and pairings, using (2) and the definition of $w_i$. For the physical versions $Y_j$ of the four columns before multiplication by $z$, and any $a\ne j$, put
$$
 T_j=\frac{(Y_j\times\dot Y_j)\cdot Y_a}{\mu_j(Y_j\cdot Y_a)}.
$$
The leading pairing in the denominator is nonzero. The rate $w_j$ is the reduction of $zh T_j$ with frozen initial scales. Some $w_r$ is initially nonzero by (2), so the ratios are reductions of $T_j/T_r$ and every residue relation lifts to positive valuation. Hence these ratios are algebraic over the one projective residue parameter, and the relations persist in the leading motion by the valuation-preserving rule. Conversely, from (3)
$$
      G_{ab}=L^2 g_{ab},\qquad
 g_{ab}=-\frac{2(z_a-z_b)^2}{P_aP_b}.
$$
The leading projective Gram ratios are recovered from $[w_s]$ in this formula. They vary. Equivalently, the cross ratio of the four $w_s$ is nonconstant, as the ratios of the $g_{ab}$ are signed cross ratios by cancellation of the factors. The normalized functions $x,y,b$ are thus algebraic functions on a curve. We work on its smooth projective normalization. The argument uses only identities of algebraic functions and Puiseux expansions, without a claim that a physical solution reaches its boundary in complex time.

## Rates determined by the potential

Let $\varphi$ solve
$$
          g\varphi=(-\mu_s(b+z_s)^2)_s,\qquad \varphi_0=0.
$$
It is well defined because $g$ has kernel exactly the constants and the right side sums to zero. Then $f_s=-4K^2\varphi_s$ by (2). Either the fastest physical spoke lengths vanish or they are units. In the first case the leading potential gives
$$
                    \Phi:=\sum_{s=1}^3 m_s \varphi_s^{1/3}=0 .   \tag{5}
$$
In the unit case $\Phi$ times a branch of $(-4K^2)^{1/3}$ equals $U/m_0\ne0$, and therefore
$$
                   K^2=\text{nonzero constant}\cdot\Phi^{-3}.    \tag{6}
$$
Indeed a nonzero $f_s$ corresponds to order $2\gamma/3$ of its physical length. Since some $f_s\ne0$, all other lengths contribute at lower reciprocal order. Consistent branches are obtained from the signed lengths and a common root of $-4K^2$. In (6), $K$ is algebraic over the normalized curve after a finite extension.

For that case we need a scalar equation which avoids reconstructing the orientation. Project (1) onto $J$ and put $p_s=J\cdot W_s$. Equations (3) give
$$
 p_s=\frac{-2\ell L}{\Delta P_s},\qquad
 L^2=\frac{\ell}{2iK\Delta},\qquad
 p_s''=-m_0 f_s p_s-\mu_s\sum_{a=1}^3 f_a p_a.                 \tag{7}
$$
Only logarithmic derivatives of $\Delta$ enter $p_s''/p_s$, and $p_a/p_s=P_s/P_a$. Thus (7) is a necessary identity in the algebraic field with the derivation (4) and $\Delta'/\Delta=K(V_l-V_k)$. At least one of the normalized coordinates varies, so separability in (4) determines differentiation on the finite extension in the unit case. More explicitly,
$$
 \frac{p_s'}{p_s}=-\frac{K'}{2K}-\frac32 K(V_l-V_k)-\frac{P_s'}{P_s}.
$$
A formal solution for $\Delta$ with these logarithmic derivatives can be used at any place. Its multiplicative constant cancels.

## Where can a cross ratio degenerate?

For each partition $ij\mid kl$ of the four labels, consider the cross ratio with numerator $(w_i-w_j)(w_k-w_l)$ and denominator $(w_i-w_k)(w_j-w_l)$. Being nonconstant, it has a zero on the projective curve. At any point the four projective entries $w_s$ cannot all agree, since $\sum\mu_s w_s^2=0$ but $\sum\mu_s\ne0$. Choose two distinct limiting entries as the reference values 0 and 1 by affine normalization. Thus $b,x,y$ are finite at this point.

A triple coincidence cannot give a zero or pole of any cross ratio. To see this take $x,y\to0$ in the coordinates of (4). The constraint on $b$ makes its limit nonzero and different from $-1$, since the mass of the singleton and the signed sum of the other three coefficients are nonzero. The logarithmic derivatives of $x,y,x-y$ divided by $K\Sigma$ then have the same nonzero limit $b$. Thus all three have the same vanishing order by taking ratios of logarithmic derivatives in a uniformizer. All cross ratios have finite nonzero limits. A zero must therefore come from exactly one coincident pair or two disjoint coincident pairs of the specified partition.

At these points the equation $\sum_s\mu_s(b+z_s)^2=0$ and (4) give the following order comparisons. A local uniformizer may always be replaced by a finite root. The order of a ratio of two derivatives is computed in the same way with respect to any such local parameter.

### Two coincident pairs

Choose $k=0$, the unique negative label, and label the partner of $k$ by $i$. Thus $x\to0,\ y\to1$ with labels $j,l$ forming the other pair. Put $u=-\mu_i-\mu_k=m_0+\mu_j+\mu_l$ and $v=\mu_j+\mu_l$. Denote the limit of $b$ by $b_*$. It satisfies
$$
                  u b_*^2=v(b_*+1)^2 .
$$
If $x$ and $y-1$ have orders $p,q>0$, (4) gives $p/q=(b_*+1)/(-b_*)$. Consequently $-1<b_*<0$, $p/q=\sqrt{u/v}>1$ and $\Sigma_*\ne0$.

In this chart $g_{ik}=g_{jl}$ tends to a nonzero constant, whereas the other two opposite pairings have poles of order $p+q$ with opposite leading coefficients. It follows that
$$
              \varphi_i\longrightarrow 0,\qquad
              \varphi_j,\varphi_l\longrightarrow c\ne0 .
$$
For example the three vectors of signs with two plus and two minus entries diagonalize $g$ on the complement of the constants. The signs constant on each of the two pairs have eigenvalue $2g_{ik}$, and the other two eigenvalues are twice the other pairings. The right side of the equation for $\varphi$ has nonzero component along the first signs by the signed mass equation. Finally $\varphi_k=0$ fixes the constant mode.

Two cube roots of the same nonzero number cannot cancel with positive weights. Thus (5) fails. In (6), $K$ tends to a nonzero limit. Let $\theta$ be a local parameter, allowing fractional orders. Then $\theta'/\theta$ has a nonzero limit by (4) for $x$, and $V_l-V_k$ tends to zero. The logarithmic equation for $\Delta$ therefore gives a unit, and $L$ is a unit by (7). The $p_s$ have order $-p$ for $s=i,k$ and $-q$ for $s=j,l$. Divide (7) for $i$ by $p_i$. Its left side tends to $p^2\lim(\theta'/\theta)^2\ne0$. On the right $f_i\to0$ and the other two terms have positive order since $p>q$. This excludes two coincident pairs.

### A single coincident pair

Choose the notation so $x,y\to a$ with $a\ne0,1$ and use $t=x-y$ as local Puiseux variable. Necessarily $b\to-a$. Otherwise the ratio
$$
      \frac{dx}{d\log t}
        =\frac{x(1-x)(b+y)}{b(1-x-y)-xy}
$$
has nonzero or infinite limit while $x$ stays finite. The mass equation gives
$$
                \mu_k a^2+\mu_l(1-a)^2=0 .
$$
In particular $\Sigma_*\ne0$, since equality to zero would also give $-a\mu_k+(1-a)\mu_l=0$, an impossibility.

The two functions $x,y$ have ordinary power series in $t$. Here is a check ruling out extra fractional powers that could affect the following coefficient comparisons. The implicit derivative of the signed mass equation in $b$ is $2\Sigma_*$ and its derivatives in $x,y$ vanish at this point. Thus $b=-a+O((x-a)^2,(y-a)^2)$, with the bound understood in the ideal generated by the indicated squares. Put $s=(x+y)/2-a$. By (4),
$$
        t\frac{ds}{dt}=-s+\text{terms of degree at least two in }s,t .
$$
Indeed the numerator of the mean velocity after dividing by $K\Sigma$ is $a(1-a)s$ to first order and the denominator for the logarithmic derivative of $t$ is $-a(1-a)$ at the point. By induction on a common fractional lattice a coefficient of positive order $j$ has multiplier $j+1$, and only integer powers can occur. Hence
$$
       x=a+t/2+O(t^2),\quad y=a-t/2+O(t^2),\quad b=-a+O(t^2).
$$

For the next calculation temporarily fix the additive constant in the solution of the $g$ system by $\psi_l=0$ instead of $\varphi_0=0$. Write
$$
 A=g_{ij}=\frac{2}{x(x-1)y(y-1)},\quad
 B=g_{ik}=-\frac{2}{y(1-x)t},\quad
 C=g_{jk}=-A-B,\qquad E_s=-\mu_s(b+z_s)^2 .
$$
Then
$$
 A\psi_j+B\psi_k=E_i,\qquad
 A\psi_i+C\psi_k=E_j,\qquad
 B\psi_i+C\psi_j=E_k .
$$
Thus
$$
        \psi_k=\frac{B E_j+C E_i-A E_k}{2BC}.
$$
Here $E_i,E_j=O(t^2)$ and $E_k$ tends to a nonzero number. Consequently $\psi_k$ has order exactly two and $\psi_i,\psi_j$ have order one with opposite leading coefficients. In particular after restoring $\varphi_s=\psi_s-\psi_0$ all three physical force coefficients are nonzero germs.

We record a restriction from the projected equation when (6) holds. Suppose $K=K_0 t^{-\kappa}(1+o(1))$ with $\kappa>0$, $K_0\ne0$. From (4)
$$
 \frac{t'}t=K(C_0+O(t)),\quad C_0=-a(1-a)\Sigma_*=-\mu_l(1-a)^2,\quad
                       V_l-V_k=-C_0+O(t).
$$
The latter uses $V_l=\mu_l(1-a)^3$ and $V_k=\mu_k a^3$ at the point. Hence $\Delta$ is $t^{-1}$ times an ordinary power-series unit, by its logarithmic equation. The order of $L$ is $(1+\kappa)/2$. In (7), $p_i,p_j$ have that same order since $P_i,P_j$ vanish simply, and $p_k,p_l$ have one order more. Let $\alpha=(1+\kappa)/2$. After division by $K^2p_i$, the left side of (7) for $i$ has limit
$$
                    \alpha(\alpha-\kappa) C_0^2 .
$$
Every term on the right tends to zero since the $\varphi_s$ all vanish and none of the ratios $p_s/p_i$ has a pole. Thus $\kappa=1$. This indicial test uses the projected equation also when $i=0$.

## Choosing which pair coincides

First suppose the negative label is a member of the coincident pair, say $i=0$. The three leading $\varphi_j,\varphi_k,\varphi_l$ have coefficients in the ratio $2:1:1$, all of order one. In (5) cancellation requires
$$
                  2^{1/3}m_j=m_k=m_l,                            \tag{8}
$$
since three positive multiples of cube roots of unity sum to zero only when the three phases are distinct and the multipliers are equal. In (6) the nonzero sum $\Phi$ has order $1/3+n$ for some integer $n\ge0$ because all three units after division by $t$ have ordinary series. Hence $\kappa=1/2+3n/2$, never one.

Now suppose the coincident pair has two positive labels. Take $l=0$ so $\varphi=\psi$. The two terms of order $1/3$ in $\Phi$ either do not cancel, or their sum has order at least $4/3$. The remaining term has order exactly $2/3$, so (5) is impossible. In (6), noncancellation gives $\kappa=1/2$, already excluded. Cancellation requires $m_i=m_j=m$ and opposite leading cube roots. We check the next order because this is precisely the case where $\kappa=1$.

Here $a$ is real by $\mu_k a^2=M(1-a)^2$. The displayed solution for $\psi_k$ gives
$$
 \varphi_k=-\mu_k a^2 t^2/4+O(t^3),\qquad
 \varphi_i+\varphi_j
      =-\tfrac14\big[m a^2(1-a)^2+\mu_k a^2\big]t^2+O(t^3).
$$
Indeed the sum is $(E_i+E_j)/A+\varphi_k$. The bracket is strictly positive. Factoring the sum of cubes now shows that the two cancelling roots have sum of order exactly $4/3$. Hence
$$
     K=K_0 t^{-1}(1+c t^{2/3}+O(t)),\qquad c\ne0 .
$$
Use a local time primitive $\tau$ vanishing at the point. Since $\Delta t$ is an ordinary unit, (7) and the equation for $t'$ give nonzero constants $c_1,c_2$ with
$$
  p_i=c_1 t(1-\tfrac12c t^{2/3}+O(t)),\qquad
  \tau=c_2 t(1-\tfrac35c t^{2/3}+O(t)).
$$
Thus $p_i$ as a function of $\tau$ has a nonzero term of order $5/3$ following its linear term. Its second derivative is unbounded, whereas every $f_s=O(t^{-1})$ and every $p_s=O(t)$, contradicting (7).

We have excluded every zero of each of the three partition cross ratios in the unit case. In the shrinking case the only possible zeros are collisions of the negative label with a positive label $j$ satisfying (8). At most one $j$ can satisfy that relation. Choose one of the other two partitions. Its cross ratio is nonconstant and has no zero on a complete curve, impossible. This completes the proposed exclusion.
