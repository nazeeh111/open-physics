# Separating shapes by the product of the three normalized masses

This is an exact algebraic lemma for [the rank-one proof](star-rank-one.md). Use its notation through equation (10), in the branch where the limiting signed lengths $\ell_i$ are pairwise distinct. We show that **in each of the five systems used below, reality of the masses implies reality of all three signed lengths**. The proof concerns unordered shapes with labels recovered from the masses. The real centers and the positivity of the potential are used only at the last step. No approximation to a root of a high-degree polynomial is needed.

## The inverse map to masses

For this section only, the signed lengths may be at any common scale. Write $x_i=\ell_i^3$, $\delta_i=x_j-x_k$ on cyclic indices, and
$$
 \begin{aligned}
 h_i&=\ell_i^2(2x_i-x_j-x_k)-(\ell_j^2-\ell_k^2)(x_j-x_k),\\
 H_0&=(\ell_1+\ell_2+\ell_3)\prod_i(\ell_j+\ell_k-\ell_i),\\
 h&=\prod h_i,\qquad N=\sum h_i x_j x_k,\qquad S_0=\sum h_i x_i .
 \end{aligned}                                                     \tag{1}
$$
The nonzero Gram determinant requires $H_0\ne0$. We claim
$$
          m_i=\nu h_i/x_i,\quad
          P=\nu H_0/2,\quad r=h/(H_0 N),\qquad \nu\ne0.        \tag{2}
$$

The rank-one force gives $p_i$ proportional to $x_i$, so $\sum m_i x_i=0$. The vector of $m_i q_i$ is proportional to the vector of $\delta_i$ by its two orthogonalities. The vanishing mixed Gram entry is therefore
$$
       \sum_i m_i x_i \big((x_k-x_i)\ell_k^2+(x_i-x_j)\ell_j^2\big)=0 .
$$
This follows by polarizing the distance formula for products of two centered linear combinations. The cyclic differences of the parenthesized coefficients are $h_i$. The two mass equations are independent. Indeed
$$
 \binom{h_1}{h_2}=
 \begin{pmatrix}
  2\ell_1^2 & \ell_3^2-\ell_1^2-\ell_2^2\\
  \ell_3^2-\ell_1^2-\ell_2^2 & 2\ell_2^2
 \end{pmatrix}\binom{x_1-x_3}{x_2-x_3}.
$$
The determinant is $H_0\ne0$ and the $x_i$ cannot all coincide by centering. Thus these cyclic differences do not both vanish.

This proves the mass formula. If $v=\ell_1\ell_2\ell_3$, the nonzero eigenvalue is $-\nu S_0/v^3$ by the off-diagonal entries of the force. The direct polynomial identity
$$
                    2\sum h_j h_k\ell_i^2=-H_0 S_0
$$
then gives $P=U_{\rm in}/\lambda=\nu H_0/2$. The Gram determinant in orthonormal labels is the ordinary two-displacement determinant $H_0/4$ times $m_1m_2m_3/(\sum m_i)$. Dividing by $P^2$ gives $r$. In particular $h,N,S_0$ are nonzero.

Take $\alpha^2=h/N$ with one common sign. Then
$$
             t_i=\alpha\,\delta_i/h_i,\qquad q_i/p_i=-t_i .     \tag{3}
$$
In fact the normalizing squared sum for $x_i$ is $\nu S_0$, and the four-body proof gave $\beta_i$ proportional to $h_i$. The normalizing squared sum for the differences $h_i$ is $\sum m_jm_k h_i^2/(\sum m_i)=\nu hS_0/N$. For the second identity, completeness of the two centered labels gives $p_i p_j+q_i q_j=-1/(\sum m_i)$ whenever $i\ne j$. Subtract the identity with $j$ replaced by $k$ to get $p_i\alpha_i+q_i\beta_i=0$. Equivalently centering gives $q_i=(m_j\beta_k-m_k\beta_j)/(\sum m_i)$. This fixes the relative sign in the exterior equation.

## Symmetric coordinates

Normalize $\ell_1+\ell_2+\ell_3=1$ since $H_0\ne0$. Use $u,v$ for the elementary symmetric functions of degrees two and three of these normalized lengths. Thus $H_0=-1+4u-8v$. Write
$$
 D=\prod_{\rm cyclic}(\ell_j-\ell_k),\quad
 \Delta=D^2=u^2-4u^3-4v-27v^2+18uv,\quad
 A_0=\frac{\sum\delta_i h_jh_k}D,\quad
 B_0=\sum\delta_j\delta_k h_i,\quad C_0=\prod(1-u-\ell_i).
$$
The alternating numerator of $A_0$ is divisible by $D$. Set
$$
 W=H_0 N,\quad E=A_0-H_0 C_0,\quad b_0=H_0 B_0,\quad c_0=H_0 C_0 .
$$
Then
$$
 a=\alpha D A_0/h,\quad b=b_0/W,\quad c=\alpha D c_0/W,\quad
          r=h/W,\quad A=ra-c=\alpha D E/W .                      \tag{4}
$$
In particular $d=0$ is precisely $E=0$.

[rank_equations.py](rank_equations.py) evaluates these expressions using polynomial arithmetic in the cubic quotient by $t^3-t^2+ut-v$. For instance $h_i$ is the value at $t=\ell_i$ of
$$
 t^2(3t^3-1+3u-3v)
 -\big((1-t)^2-4(t^2-t+u)\big)(1-t)(1-t-u).
$$
For any element $X$ the three values sum to its trace and multiply to its norm. The adjugate has values $X_jX_k$. These identities follow by evaluation at three distinct roots and hence as polynomial identities. The expression for $D\delta_i$ is
$$
          -(3t^2-2t+u)\big((1-t)^2-4(t^2-t+u)\big)(1-t-u).
$$

## The five systems

For a triple of polynomial expressions $X_i$ let $C(X)=2\sum X_i^2-(\sum X_i)^2$. A relation between three signed square roots adding to zero requires $C(X)=0$ for their squares.

Each of the four cases with $d=0$ requires $E=0$ and one more equation from this list.

1. **Vanishing exterior sum.** Use $C(X)=0$ with $X_i=h_i^2(\ell_j\ell_k)^9$ by squaring the relation $S=0$ after clearing common factors.
2. **Regular coefficient at one.** Use $b_0+3h+12W=0$ from (8) in the rank-one proof.
3. **First correction at one half.** Evaluate $P(z)=(z-4)^2(b_0-h)-12(W(z+4)+h(z-4))$ at $1/4$. This is (6) since $k=-1/(b-r)$.
4. **Earlier correction.** Take the resultant in $z$ of $P(z)$ and $Q(z)=h(10z^2-56z+64)+W(15z^2-24z+48)$ using (7). The two quadratics give $(P_0Q_2-P_2Q_0)^2-(P_0Q_1-P_1Q_0)(P_1Q_2-P_2Q_1)$, with subscripts for coefficients.

In the fifth case $d\ne0$. Define
$$
 F=3\Delta H_0 E^2+3b_0^2+18b_0 h+16b_0 W+27h^2+48hW-240 W^2 .
$$
By (8)–(9) in the rank-one proof the ratio of the two exterior sums is $T/S=-3F/(8\alpha D E W)$. Thus the first equation in this case is $C(X)=0$ for
$$
 X_i=(-3Fh_i+8H_0 hE D\delta_i)^2(\ell_j\ell_k)^9 .
$$
Use the primitive integer polynomial $L$ obtained by removing its content. Here and below primitive means division by a common integer, without dividing out any nonconstant factors.

The other equation is (10). First multiply its left side by $8r^2 A^2 H/3$ with $H=A^2+r(b-r)^2$ as in the rank-one proof. After (9) this gives a polynomial in $a,b,c,r$. For each monomial $a^i b^j c^k r^l$ put $n=l+(k-i)/2-2$. Substitution from (4) and multiplication by $W^4/r^2$ give the monomial
$$
     A_0^i b_0^j c_0^k(\Delta H_0)^{(i+k)/2}
                    h^n W^{4-i-j-k-n}.
$$
All exponents are nonnegative integers on the actual support. Call the primitive result $G$. The script also verifies the moment in (10) by taking the quadratic coefficient of a remainder, and checks that the reduced representative for $D(t)$ is
$$
 3/2+aV/6+b/(2r) - (V/6+a/(2r))t + t^2/(2r).
$$

## Exact projection and separation

Run `python3 -B check_rank_separation.py` in this directory with Python 3.10+, SymPy and a C++17 compiler. Set `CXX` to the compiler path if necessary. This builds the helper in a temporary directory. No saved coefficient tables or fitted approximations enter the proof. Assertions must be enabled.

The following describes the actual certificate. The checked inputs are the integer coefficient arrays from [rank_equations.py](rank_equations.py). A projected polynomial is a resultant eliminating $v$. Its vanishing is necessary for the simultaneous vanishing of the two input polynomials.

| Equations | Projection degree | Degree after exceptional fibers |
|---|---:|---:|
| $E$, vanishing exterior sum | 85 | 46 |
| $E$, regular | 20 | 7 |
| $E$, first half | 20 | 7 |
| $E$, earlier | 80 | 14 |
| $G,L$ | 1500 | 548 |

### Four smaller projections

The first four resultants are computed over the integers. The low-degree factors have roots $u=0,1,1/4,3/4$, roots of $3u^2-3u+1$ or roots of $67u^3-139u^2+91u-18$. Only a subset occurs in each calculation. Their common values of $v$ are covered as follows.

| $u$ | Possible $v$ | Forbidden zero |
|---|---|---|
| $0$ | $0,-1/8$ | $vH_0$ |
| $1$ | $0$ | $v$ |
| $1/4$ | $0$ | $v$ |
| $3/4$ | $1/4$ | $H_0$ |
| quadratic | $u/3$ | $\Delta$ |
| cubic | $(9-35u+31u^2)/6$ | $N$ |

For the first two rows the first polynomial $E$ alone gives the list. For the others substitution modulo the defining polynomial of $u$ verifies a common root over the rationals at each fiber, as well as the indicated invalidity. A modular gcd of degree one bounds the number from above by the argument below.

### The large projection

$G,L$ have degrees in $v$ of 16 and 49, with nonzero **constant** leading coefficients. Their degrees with weights $2,3$ on $u,v$ are 60 and 176. Hence
$$
   2\deg_u\operatorname{Res}_v(G,L)
                \le49\cdot60+16\cdot176-3\cdot49\cdot16=3404 .
$$
Indeed each determinant monomial uses 49 coefficients of $G$ and 16 of $L$ with total $v$ index $49\cdot16$. The sums of absolute integer coefficients of $G,L$ are below $2^{61},2^{145}$ respectively, so every resultant coefficient is bounded by $65!\,2^{61\cdot49+145\cdot16}$.

[rank_resultant.cpp](rank_resultant.cpp) evaluates the polynomial at 2048 distinct roots of unity for each of 205 primes and applies the inverse finite Fourier transform. The roots have exact order 2048 by a checked half-power. The primes are tested by trial division and all are below $2^{30}$. Each sum of two residues fits in 32 bits and each product fits in 64 bits. At each point the computation uses ordinary Euclidean remainders. For input degrees $n\ge m>0$ and remainder degree $k$, the next resultant in reversed order is multiplied by $(-1)^{nm}$ times the second leading coefficient to the power $n-k$. The constant leading coefficients are checked to stay nonzero. [The Python driver](check_rank_separation.py) reconstructs the unique signed integers by the Chinese remainder theorem. The product of primes has 5947 bits and is checked against twice the coefficient bound. This certifies the exact degree and every coefficient over the integers.

After removing the content, the driver performs exact division by seven powers of integer polynomials in $u$. The precise polynomials and values $v_0(u)$ are at the top of that file.

| Degree of factor | Power removed | Common degree in $v$ | Invalidity at $v_0$ |
|---:|---:|---:|---|
| 5 | 4 | 1 | $\Delta=0$ |
| 7 | 8 | 2 | $E=0$ |
| 1 | 40 | 4 | $\Delta=0$ |
| 1 | 108 | 4 | $v=0$ |
| 2 | 120 | 4 | $\Delta=0$ |
| 1 | 168 | 6 | $H_0=0$ |
| 1 | 320 | 8 | $v=0$ |

For every removed factor the driver checks in characteristic zero that each of the two equations is divisible by $(v-v_0)^k$ on this fiber, where $k$ is the common degree in the table. It checks the forbidden polynomial at the same $v_0$. Modular gcds bound the common degree by $k$. Thus all common roots on these fibers have been covered. The factor with $E=0$ is forbidden specifically in the fifth system.

### Why one modular check can establish separation

All remaining tests use the prime $p=536881153$ and an entire polynomial quotient, without assuming irreducibility of the polynomial. The arithmetic in [rank_quotient.py](rank_quotient.py) uses lists of coefficients in ascending order. To speed up a long convolution it packs the coefficients as nonnegative digits in a power-of-two base greater than the maximum individual convolution coefficient. Integer multiplication and unpacking are therefore exact. Remainder reduction checks cancellation of the high terms. Every inversion uses the extended Euclidean algorithm and checks that the product is one.

For a degree bound on a removed fiber, work over the ring modulo its $u$ polynomial and $p$. The defining polynomial keeps its degree and is squarefree there. The first input in $v$ has leading coefficient a unit. Every division uses a unit, so specializing at **any** root in an algebraic closure of the prime field gives the computed gcd degree. For any characteristic-zero root of the defining $u$ polynomial one may reduce at a prime above $p$ since its leading coefficient is a unit at $p$. The gcd degree cannot decrease on reduction. For example use the nullity of multiplication by the second polynomial on the quotient by the monic first polynomial. Any upper bound obtained this way therefore holds for all characteristic-zero roots.

For each residual factor $F_0(u)$ of degree $46,7,7,14,548$ use the quotient $\mathbb F_p[u]/F_0$. The reductions are squarefree with the same degree. Euclidean division in $v$ gives a **linear** gcd and all degrees of the successive remainders down to the linear one drop by exactly one after the first input of smaller degree. Thus over the corresponding characteristic-zero quotient all those same leading coefficients are invertible and the same divisions are valid. At every root of $F_0$ there is a common finite $v$ since the resultant vanishes and the first leading coefficient is nonzero. So its unique value is given by the linear remainder. Its coefficients reduce to the ones used in the modular calculation. Equivalently, each inverse lifts by the adjugate of a multiplication matrix with determinant nonzero modulo $p$.

Let $e_2,e_3$ be the elementary symmetric mass functions after dividing each of the three masses by their sum. Equations (1)–(2) give
$$
         e_2=\frac{v^3\sum_i h_j h_k x_i}{N^2},\qquad
         e_3=\frac{v^6 h}{N^3}.
$$
The following are unit tests in each residual quotient.

* $N$ is invertible and the discriminant of the normalized mass cubic $t^3-t^2+e_2t-e_3$ is invertible.
* The characteristic polynomial of multiplication by $e_3$ has no repeated root. The driver obtains it by Newton identities from the traces of powers, with all indices strictly below $p$.

Both assertions hold in characteristic zero because the respective determinants and discriminants reduce to units. The first gives distinct masses at each possible residual point. The second says that **no two projected roots share their normalized mass product** in the same system.

Finally each system has real coefficients. A real mass triple gives a real product $e_3$, so conjugation fixes the projected root $u$ and the unique common value $v$. This fixes the unordered triple of normalized signed lengths. Its induced permutation fixes the assigned normalized masses by (2). As they are distinct, every normalized signed length is real. Restoring the common scale preserves reality, since the actual inner potential at the pole is the nonzero real number $U$. This proves the lemma.
