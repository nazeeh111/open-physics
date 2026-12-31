# Four maximal poles with four equal masses

All masses are one. Use the one-dimensional reduced phase field of a proposed spatial Newtonian constant-inertia motion. Assume that at a pole the four maximal lengths are precisely the crossing edges of the two pairs $12,34$. We prove the following local statement.

**The only remaining possibility has bounded center difference, equal limiting binary frequency squares, and cancellation within each diagonal of the four signed crossing reciprocals.** As a result, all complementary signed length sums are bounded at the pole. The last section shows how the local result excludes a curve with only such poles.

## Notation and earlier reductions

Use [the four-pole calculation](cycles.md). Its unit-length argument, frame construction and initial equations do not require distinct masses. Write
$$
 u=q_2-q_1,\quad v=q_4-q_3,\quad w=\tfrac12(q_3+q_4-q_1-q_2),
 \qquad P=u^2,\quad Q=v^2,\quad W=w^2 .
$$
Thus $I=P/2+Q/2+W$. Put $R=u\cdot v,\ V=v\cdot w,\ T=u\cdot w$. All products here are complex bilinear, except inequalities applied to the original real motion. For $e,d\in\{1,-1\}$ the crossing vectors and squares are
$$
 D_{ed}=w+e u/2+d v/2,\qquad
 l_{ed}^2=W+(P+Q)/4+e T+d V+ed R/2 .
$$
Let $\Phi=\sum_{e,d}1/l_{ed}$ be the contribution to the potential. The equations are
$$
 u''=-a u+F_u,\quad v''=-b v+F_v,\quad w''=F_w,\quad
 a=2/r_{12}^3,\quad b=2/r_{34}^3,
$$
$$
 F_u/2=\partial_u\Phi,\qquad F_v/2=\partial_v\Phi,\qquad F_w=\partial_w\Phi .
$$
Here the vector derivatives include the signed square-root branches. In particular $F_u=-\sum e D_{ed}/l_{ed}^3$ and the other two replace $e$ by $d$ and 1. We use
$$
            P'''+aP'=2(u\cdot F_u)'+4u'\cdot F_u                  \tag{1}
$$
and its analogue for $Q$. In the moving frame put $z$ equal to a reciprocal maximal length up to a unit. A star subscript denotes the coefficient at order $-1$ of a vector, a numerical subscript on a scalar denotes its Puiseux coefficient. We may arrange $z'=\sigma z$ exactly when $\sigma=(z'/z)_0\ne0$; integrating the regular part of the time differential gives this normalization. The three outside forces are $O(z^2)$ in the moving frame. The two binary lengths are units, $u_*,v_*,w_*$ are null and span a nondegenerate plane, and the leading skew frame matrix $S$ preserves its two null lines. These facts are proved in the earlier calculation.

## Different normalized centers

Suppose $w_*\ne0$. We have $\sigma\ne0$. Every nonzero leading binary vector lies on the null line opposite $w_*$, with derivative at that order equal to $-2\sigma$ times itself. Relabel so $u_*\ne0$. If $v_*\ne0$, equation (4) of the earlier calculation requires the leading reciprocal sum $C=\sum c_{ed}$ to be zero, where $c_{ed}=(1/l_{ed})_1$. But the four leading crossing squares are $\pm T_{-2}\pm V_{-2}$, all nonzero. Pairing opposite squares, cancellation would require
$$
 \frac{T_{-2}+V_{-2}}{T_{-2}-V_{-2}}\in\{1,-1\}
$$
because the two signed reciprocal sums have numerators of the form $\pm1\pm i$ after a square root is factored out. Neither value is possible since both leading products are nonzero. Thus $v_*=0$.

We recall the formal change of frame from the four-pole calculation, since no single-valued continuation of physical coordinates is assumed. In a null basis ordered $-,+,0$ with square $2xy+h^2$, $S=\operatorname{diag}(-\sigma,\sigma,0)$. At positive order $j$ one removes the skew coefficient of the connection by a formal orthogonal change tangent to the identity. The relevant operator $j\sigma+\operatorname{ad}_S$ on skew matrices has eigenvalues $j\sigma,(j\pm1)\sigma$. The possible resonance at one acts nontrivially from the leading direction of $w$ to the normal. Its coefficient vanishes by $w'=O(z)$ in the original frame. The inductive product exists formally on the Puiseux lattice. Multiplying the first component by $z^{-1}$, the second by $z$, removes the constant connection. This leaves a formal inertial frame with scalar derivative $\sigma z\partial_z$ and the same bilinear products. In it the forces on all three vectors have respective component orders at least $1,3,2$.

The center $w$ is bounded in that inertial frame, with nonzero constant plus component. The two binary vectors have orders
$$
      u:\ (-2,2,\ge2),\qquad v:\ (-n,n,\ge n),\qquad
      0<n<2,\qquad a_0=-4\sigma^2,\quad b_0=-n^2\sigma^2.       \tag{2}
$$
Here $n$ is rational. Indeed on any component below its force order the first power must be a root of the limiting oscillator. For $v$ the original frame bounds become orders strictly greater than $-2,0,-1$, respectively. A negative root in the normal component could not occur since its square would then diverge while the product of the two other components stays bounded. The unit square therefore forces a negative root in the minus component with its positive opposite in the plus component. More explicitly, if the negative exponent is $-n$, the plus component has order at least $n$ since $n<2<3$; a negative normal term cannot be canceled. If the minus component did not diverge, the normal could not have a nonzero constant since $b_0\ne0$. The argument for $u$ is identical with its known leading order. These observations establish (2) for arbitrary signs of the reciprocals.

### Why only frequency ratio two to one remains

If $C\ne0$, equations (3)–(4) of the earlier calculation already require $n=1$. If $C=0$, the signs in each row $e$ are opposite, since the two rows have opposite leading squares. Suppose $n\ne1$ and put $p=\min(n,2-n)\in(0,1)$, $j=1+p$. We use the first correction that distinguishes the two columns in each row:
$$
 A=\begin{cases}\sum c_{ed} d V_{-n}/(e T_{-2}),&n>1,\\0,&n<1,\end{cases}\qquad
 B=\begin{cases}\sum c_{ed} d R_{-2+n}/(2T_{-2}),&n<1,\\0,&n>1.\end{cases}
$$
In (2), the indicated coefficients of $V,R$ are nonzero by pairing the leading minus component of one vector with the leading plus component of the other. Thus the one active sum is nonzero, since its two row contributions have ratio $\pm i$. The expansion of the signed crossing reciprocals gives $\Phi_j=-(A+B)/2$, with no earlier terms. Any corrections to $T$ common to both columns cancel until multiplied by a term that distinguishes them.

Here are the corresponding radial terms at order $j$. They follow by inserting the four $D_{ed}$ in the force identities, with $u'\cdot v\sim-2\sigma R$, $u\cdot v'\sim n\sigma R$, and $v'\cdot w\sim-n\sigma V$:
$$
 \begin{array}{c|c}
 \text{quantity}&\text{coefficient}\\\hline
 u\cdot F_u/2&(3A+B)/4\\
 u'\cdot F_u/(2\sigma)&-(3A+B)/2\\
 v\cdot F_v/2&-(A+B)/2\\
 v'\cdot F_v/(2\sigma)& n(A-B)/2\\
 w\cdot F_w&(A+3B)/4.
 \end{array}
$$
There are no terms of lower order in this table. Also $(w')^2=O(z^4)$ by the force component orders. Therefore $W$ has no variation before $j$, and the same is true of $P,Q$ by inertia and potential since $a_0\ne b_0$. Now (1), its counterpart and the center equation give
$$
 \sigma^2 P_j/2=\frac{(j-4)(3A+B)}{2j(j^2-4)},\qquad
 \sigma^2 Q_j/2=\frac{-j(A+B)+2n(A-B)}{j(j^2-n^2)},\qquad
 \sigma^2 W_j=\frac{A+3B}{2j^2}.
$$
A vanishing denominator in the second formula would have a nonzero numerator. Their sum must vanish. For $n<1$ this would force $n^4+2n^3-2n^2+1=0$, and for $n>1$ it would force $n^4-6n^3+14n^2-24n+21=0$. Neither monic integer polynomial has a rational root in its open interval. This leaves $n=1$.

### Normalization at the mixed resonance

By the inertial frame computation of angular momentum in the four-pole argument,
$$
 J^2=-\sigma^2(2P_0/2+Q_0/2)^2,\qquad
 U=-\sigma^2(4P_0/2+Q_0/2).
$$
Indeed $w'\to0$, the two binary axial contributions have common sign in the null frame, bounded minus components and vanishing plus components. If $q=Q_0/P_0$, then $q^3=16$ and
$$
               U J^2=\frac{(4+q)(2+q)^2}{32}.
$$
The nonreal choices have nonzero imaginary part, since their imaginary contribution is proportional to $20-8\sqrt[3]{16}\ne0$. Thus $q=2r$ with $r=\sqrt[3]{2}>0$. The signed ratio of the two limiting lengths is the positive cube root of four. They are therefore positive, by $U>0$. Scale the first limiting length to one, giving
$$
 P_0=1,\quad Q_0=2r,\quad\sigma^2=-1/2,\qquad U=1+1/r^2 .
$$
Scale $z$ and the null basis so that the minus component of $u$ has leading coefficient one and the plus component of $w$ has constant term one. Both can be done since their pairing has a nonzero coefficient at $-2$. A constant null rotation preserving the minus axis removes the limiting normal component of $w$. Write the three vectors in order $-,+,0$:
$$
 \begin{split}
 u&=(z^{-2}(1+\cdots),z^2(1/2+\cdots),z^2(H+\cdots)),\\
 v&=(z^{-1}(a+\cdots),z(r/a+\cdots),z(K+\cdots)),\\
 w&=(E+\cdots,1+\cdots,0+\cdots).
 \end{split}
$$
Here $a\ne0$ now denotes an amplitude, replacing the earlier coefficient notation. The two normal amplitudes $H,K$ are unrestricted. The constant $E$ is real and positive. Indeed $2E=I-(1+2r)/2$, and $IU^2\ge54$ by convexity on the real orbit.

Order the four leading signed reciprocals $c_{ed}$ as $++,+-,-+,--$. They are $(\pm1,\pm1,\pm i,\pm i)$. Up to row and column exchange and rescaling $z$, the choices are
$$
 A=(1,1,i,i),\quad B=(1,1,i,-i),\quad C=(1,-1,i,-i).
$$
Indeed replacing $z$ by $-z$ changes all signs; interchanging the first binary endpoints and multiplying $z$ by $i$ exchanges rows with a common imaginary multiplier. Interchanging the second binary endpoints exchanges columns. These operations leave the normalized form of the expansions intact.

### Exact coefficient obstruction

Here is the full recurrence, to specify and reproduce the elimination in [exp.py](exp.py) and [forced_check.py](forced_check.py). Let $D=z\partial_z$. In the normalized units the vector equations are
$$
 \begin{split}
 D^2 u&=4u/P^{3/2}+2\sum e D_{ed}/l_{ed}^3,\\
 D^2 v&=v/(Q/Q_0)^{3/2}+2\sum d D_{ed}/l_{ed}^3,\\
 D^2 w&=2\sum D_{ed}/l_{ed}^3 .
 \end{split} \tag{3}
$$
Here $l_{ed}^{-3}=c_{ed}^3 z^3(z^2l_{ed}^2/e)^{-3/2}$. All fractional powers use constant term one. Their coefficients follow from $f y'=b y f'$ for $y=f^b$. The three displayed powers of each vector are removed before indexing the remaining series by a common order $n$.

At each positive step the remote terms in these shifted equations use only lower orders, since the shift to the plus or normal component on the left is at most two while the remote force has the factor $z^3$. For each binary the new minus and plus coefficients $x,y$ have linear system
$$
 \begin{pmatrix}
 (n-p)^2-p^2+3p^2 UV/L &3p^2 U^2/L\\
 3p^2 V^2/L &(n+p)^2-p^2+3p^2 UV/L
 \end{pmatrix}
 \binom{x}{y}=\binom{R}{T}.
$$
Here $p=2,1$ is the frequency, $U,V$ denote the leading minus and plus amplitudes of that binary, $L=2UV$ its limiting square, and the right side uses the previously known coefficients with the unknowns set to zero. Its determinant is $n^2(n^2-p^2)$. After these two entries, the normal equation has factor $n(n+2p)$. The center equation has factor $n^2$. Thus every noninteger Puiseux coefficient vanishes by induction on the discrete exponent lattice. At $n=p$, solve the first row together with the inertia equation once the other binary is computed. These rows are independent since the determinant with the inertia row $(2V,2U)$ is $-2p^2 U$. Retain the consistency check $M_{11}T-M_{21}R$ on the omitted row. At all other orders retain the inertia residual $P_n+Q_n+2W_n$.

All the following are necessary equations. The checks work over the exact coefficient ring $\mathbb Q[i,r,a,a^{-1},E,H,K]$, with $i^2=-1$, $r^3=2$.

* **Case A.** Put $X=i a^2$. The third inertia residual divided by $1-i$ and the fourth residual are
$$
 \begin{split}
 0&=A_0+112 E/45-7X/6+31 r^2/(120 X),\\
 0&=B_0-64 E+(42+19r^2/2)X+(57r/20-23r^2/10)/X,\\
 A_0&=514/3+3829r/30+640r^2/3,\quad
 B_0=-46411/45+2604r/5-2048r^2 .
 \end{split}
$$
The imaginary part of the first forces $X$ real. If $X>0$, eliminating $E$ leaves a positive combination of $1,X,1/X$. If $X<0$, solving both equations for $1/|X|$ gives incompatible bounds. Explicitly, $670<A_0<680$, $-3700<B_0<-3620$, $31r^2/120>2/5$, $0<23r^2/10-57r/20<1/10$. The first equation makes $(23r^2/10-57r/20)/|X|<(680+112E/45+7|X|/6)/4$, whereas the second requires this to exceed $3620+64E+42|X|$. These bounds follow from $1.259<r<1.260$.
* **Case B.** The second compatibility condition is $12ia-2ir/a=0$, so $a$ is real and nonzero. The imaginary part of the third inertia residual is
$$
              98/(15a)+36a+146r/(45a)+122r^2a/15,
$$
which cannot vanish.
* **Case C.** The second compatibility condition gives $a^2=-ir/6$. The coefficient field is now generated by $i$ and the real $X=(1+i)a$, satisfying $27X^6=2$. The latter polynomial is Eisenstein at 2 and the field generated by $X$ is real, so adjoining $i$ has degree two. A specialization of this field's coefficient ring at 101 is $i\mapsto10,\ r\mapsto26,\ a\mapsto23$. All denominators used below have nonzero reductions. No assumption about reducing unknown solution coordinates modulo a prime is made.

For case C, the fourth residual determines $K^2=k(E)$ affinely. Substitute this and write $Y=H^2, Z=HK$. The sixth and eighth residuals are linear in $Y,Z$. Denote their determinant by $d$ and their Cramer numerators by $y,z_*$. They satisfy $dY=y, dZ=z_*$ even when $d=0$. Hence
$$
             d y k-z_*^2=0 .
$$
Multiply the tenth residual by $d^2$, then replace $dY,dZ$ by $y,z_*$. This gives a second necessary polynomial in $E$. The coefficients of both polynomials through degree six, in increasing order and reduced at 101, are
$$
 \begin{array}{c|rrrrrrr}
 &0&1&2&3&4&5&6\\\hline
 d y k-z_*^2&4&97&10&25&51&19&33\\
 d^2\cdot\text{tenth residual}&20&19&7&80&35&15&6 .
 \end{array}
$$
For the degree check, the sixth and eighth linear systems have coefficient degrees at most zero and one, and constant-side degrees at most two and three. Hence $d$ has degree at most one and each Cramer numerator at most three. In the tenth equation the coefficient of a monomial of total degree $m$ in $Y,Z$ has degree at most $4-2m$ in $E$. These support checks are made before reduction. The two reduced degree-six polynomials have greatest common divisor one. Thus their Sylvester determinant is nonzero modulo 101 and hence nonzero in characteristic zero, so no complex common root exists. This excludes the different-center case.

## Coinciding normalized centers

Now $w_*=0$. The leading binary vectors are independent null vectors with $R\sim R_* z^{-2}$, $R_*\ne0$. The argument for coinciding normalized centers in [the four-pole calculation](cycles.md) proves $\sum c_{ed}=0$ both for slow drift and for nonzero $\sigma$. Thus
$$
 c_{-e,-d}=-c_{ed},\qquad c_{+-}=\pm i c_{++}.
 \tag{4}
$$
If $\sigma=0$, the earlier argument gives bounded $w$ and equal limiting frequency squares. Indeed the two leading frame eigenvalues are opposite and nonzero, and an unbounded $w$ would have leading term on their nonisotropic normal axis since $w''=O(z^2)$. This contradicts bounded $W$. Thus we need only treat $\sigma\ne0$. Write
$$
 j=-1+q,\quad k=-1-q,\quad
 (zu')_0=\sigma j u_*,\quad (zv')_0=\sigma k v_*,
 \quad a_0=-\sigma^2 j^2,\quad b_0=-\sigma^2 k^2 .
$$
If $q=0$, the leading skew matrix vanishes and again $w$ is bounded by $w''=O(z^2)$, now since any negative order $d$ would give the nonzero factor $\sigma^2 d^2$. Suppose henceforth $q\ne0$, so $a_0\ne b_0$.

### A bound for the center velocity

We show $w'=O(z^2)$ in the original bounded moving frame. Orders in this section are orders in that frame. The two scalar products $T,V$ have orders strictly greater than $-2$. Define $p$ to be the minimum of these orders and 1. By (4), the signed crossing potential is odd in $(T,V)$, and expansion gives
$$
      \Phi=O(z^{3+p}),\qquad
      w\cdot F_w=O(z^{3+p}).
$$
Indeed, paired square roots have opposite signs, equal base square $edR/2+W+(P+Q)/4$ and opposite additions $eT+dV$. The expansion begins with
$$
 \Phi=z^3(f T+g V)+o(z^{3+p}),\qquad
 f=-\tfrac12\sum e c_{ed}^3,\quad g=-\tfrac12\sum d c_{ed}^3,
 \tag{5}
$$
where both constants are nonzero by (4). The derivative with respect to $W$ has order at least $5+p$.

Suppose the order $l$ of $w'$ were below 2. Since $w''=O(z^2)$, the leading vector of $w'$ is an eigenvector of the skew matrix $S$ with eigenvalue $-\sigma l$. The order cannot be zero, because this would give a nonisotropic axis vector contrary to the zero constant term of $W''=2(w')^2+2w\cdot F_w$. A negative order is impossible too. In that case $l$ is the smallest of the three real indicial orders $0,\pm q$. A lower leading order of $w$ would have to be one of those same three orders. At order $l$, the coefficient of $w'$ would therefore lie simultaneously in the image and kernel of the diagonalizable matrix $l\sigma+S$, impossible. Thus $0<l<2$, and after interchanging the binaries take $q=l$. The potential case $l=1$ would give $a_0=0$, impossible.

Set $C=u\cdot w'$, $D=v\cdot w'$. Pairing with the two null lines gives $\operatorname{ord}C=l-1=j$, $D=o(z^j)$. The derivative of $(w')^2$ has order at least $l+2$ by the center equation. Thus $W-W_0=O(z^m)$ with $m=\min(l+2,3+p)$, and inertia and potential then imply $P-P_0,Q-Q_0=O(z^m)$ since $a_0\ne b_0$. Use
$$
 T''+aT=2 C'-u\cdot F_w+w\cdot F_u,qquad
 V''+bV=2 D'-v\cdot F_w+w\cdot F_v.                        \tag{6}
$$
The final two terms on each right side are $O(z)$. The first equation therefore has nonzero forcing at the indicial root $j\in(-1,1)$. For $j<0$ no earlier term in $T$ is possible, since its roots are $\pm j$. For $j>0$, the only possible earlier power of either scalar is $-j$, since $k<-2$, and both scalars have orders greater than $-2$. Thus $p\ge-j$ and $m>2j$. In both cases the variation of $a$ cannot contribute at order $j$, so the forcing cannot be matched. This proves $w'=O(z^2)$.

### A leading homogeneous mixed product

Suppose first that $p<1$. Then $C,D=O(z)$, and (6) forces $p$ to be one of $\pm j,\pm k$. The squares of the two frequencies are different. Interchange the binaries if necessary so $T$ has that order, $V=o(z^p)$, $p=\pm j$. Put $S_*=f T_p\ne0$ and $n=3+p\in(1,4)$. Since $(w')^2=O(z^4)$, the first possible changes in $P,Q,W$ are at order $n$, by (5), inertia and the potential.

At this order the source terms are
$$
 \begin{array}{c|c}
 \text{quantity}&\text{coefficient divided by }S_*\\\hline
 u\cdot F_u/2&-1/2\\
 v\cdot F_v/2&-3/2\\
 u'\cdot F_u/(2\sigma)&p-3j/2\\
 v'\cdot F_v/(2\sigma)&-3k/2\\
 w\cdot F_w&1 .
 \end{array}
$$
For example $u\cdot F_u/2=T\Phi_T+R\Phi_R+2P\Phi_P$ and $R\Phi_R$ has coefficient $-3S_*/2$ by the inverse power $R^{-3/2}$ in the first odd term. For the velocity pairing use $u'\cdot w=T'-C$ and $u'\cdot v\sim\sigma jR$. The other entries follow from the same expansion. Consequently
$$
 \frac{\sigma^2 P_n}{2 S_*}=\frac{-n+4p-6j}{n(n^2-j^2)},\qquad
 \frac{\sigma^2 Q_n}{2 S_*}=\frac{-3(n+2k)}{n(n^2-k^2)},\qquad
 \frac{\sigma^2 W_n}{S_*}=\frac{2}{n^2}.
$$
At a vanishing denominator the corresponding numerator is nonzero. Otherwise the sum must vanish. For $p=j$ the resulting equation is $2q^3+8q^2+8q+3=0$, with $q=1+j$ rational. It has no rational root. For $p=-j$ the equation is $7-6j+10j^2-2j^3=0$, impossible on $-1<j<2$ since it exceeds $7-6j+6j^2>0$. This excludes $p<1$.

### The first forced mixed products

We have $T,V=O(z)$, so the first possible variations in $P,Q,W$ have order four. From (5) one obtains
$$
 (u\cdot F_w)_1=gR_*,\qquad (v\cdot F_w)_1=fR_*.
$$
Thus differentiating $C,D$ gives
$$
 \sigma(1-j)C_1=gR_*,\qquad \sigma(1-k)D_1=fR_*.
$$
In particular neither $j$ nor $k$ is 1. Neither is $-1$, since $q\ne0$. Equation (6) then gives
$$
           T_1=\frac{gR_*}{\sigma^2(1-j)^2},\qquad
           V_1=\frac{fR_*}{\sigma^2(1-k)^2}.
$$
The normal component of $w'$ has zero coefficient at order two because $F_w$ has only leading plane components. Consequently $((w')^2)_4=2C_1D_1/R_*$.

Put $A=(1-j)^{-2}, B=(1-k)^{-2}$, $S_*=fgR_*/\sigma^2\ne0$. The terms $fT_1,gV_1$ are $S_* A,S_* B$; the coefficients of $u'\cdot w,v'\cdot w$ at order one are $\sigma j T_1,\sigma k V_1$. The same gradient calculation as above gives
$$
 \frac{\sigma^2 P_4}{2 S_*}=-\frac{(4+2j)(A+3B)}{4(16-j^2)},\qquad
 \frac{\sigma^2 Q_4}{2 S_*}=-\frac{(4+2k)(B+3A)}{4(16-k^2)},\qquad
 \frac{\sigma^2 W_4}{S_*}=\frac{2(A+B)+4/((1-j)(1-k))}{16}.
$$
The resonances $j=\pm4$ or $k=\pm4$ have nonzero numerator and are impossible. The sum equals
$$
     \frac{6(q^4+4q^2+35)}{(q^2-25)(q^2-9)(q^2-4)^2}.
$$
By inertia $q^2=-2\pm i\sqrt{31}$.

This last possibility contradicts real angular momentum. The leading skew matrix has eigenvalues $0,\pm q\sigma$ with nonreal $q$. Thus a nonzero conserved vector in the moving frame has order zero and axial limiting direction. Its leading order $l$ would otherwise make $l\sigma+S$ singular for a nonzero rational $l$. Put $I_1=P_0/2,I_2=Q_0/2$. Projection onto the plane of $u,v$ as in [the matching calculation](rectangle.md) yields
$$
        J^2=-\sigma^2(j I_1-k I_2)^2,qquad
        U=-\sigma^2(j^2 I_1+k^2 I_2).
$$
Indeed the transverse coefficients of $u',v'$ in this plane, multiplied by $R$, tend to $-\sigma j P_0,-\sigma kQ_0$ by differentiating their squares; the center angular term vanishes. Since the unit masses give $(I_2/I_1)^3=(j/k)^4$, choose $x$ with $x^3=j/k,\ x^4=I_2/I_1$. Then
$$
        UJ^2=\tfrac12(1+x^{-2})(1-x)^2
             =\tfrac12 y(y-2),\qquad y=x+x^{-1}.
$$
For this to be real and nonnegative, $y$ must be real. A nonreal $y$ with real product would have real part one, giving negative product. But
$$
            y^3-3y=j/k+k/j=2(1+q^2)/(1-q^2)
$$
is nonreal. This contradiction proves that coinciding normalized centers require bounded $w$ and equal limiting binary frequency squares.

## Global conclusion

At every pole still possible, $r_{12},r_{34}$ are units and their cubes agree. By (4) the signed crossing lengths have opposite leading coefficients on each diagonal. Because $w$ is bounded, the difference of the two corresponding **squares** is $O(z^{-1})$. Their signed difference has order $-1$, so their signed sum is bounded. The same reasoning works in any labeling. Thus if the curve has only four-maximal-edge poles, each of the three complementary sums $r_{ij}+r_{kl}$ is bounded at every place and is constant on the complete normalized curve.

At the pole under consideration put $A=r_{12}+r_{34}$, so by the limiting cube equality and $U=1/r_{12,0}+1/r_{34,0}$ we have $A U\in\{1,4\}$. On the original positive real orbit,
$$
          A U>A(1/r_{12}+1/r_{34})\ge4.
$$
This is impossible. In combination with the other pole exclusions, it rules out a varying distance curve for four equal masses in three dimensions.
