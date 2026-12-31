# A lone zero cannot occur on a generic infinity curve

Assume the three independent mass ratios are algebraically independent and the spatial four-body signed distance closure is a surface. At infinity no irreducible component has just one homogeneous zero.

The proof first limits all such components to an exceptional line in squared coordinates. A connectedness argument then excludes that line. The argument uses the preceding exclusion of all two-zero components.

## Local setup

Take the exceptional edge 12. Use the notation, forces and scalar radial identity of [the single-zero calculation](infinity.md). Thus $u=z(q_2-q_1)$, $W_j$ is body $j$ relative to the 12 center scaled by $z$, $m=m_1+m_2$, $\alpha=m_2/m,\ \beta=m_1/m$. The physical 12 length is a unit tending to $B=m_1m_2/U$. Write $X=(u,W_3,W_4)$. At the initial limit
$$
   u_*^2=0,\qquad a_j=W_{j,*}^2,\quad b_j=2 u_*\cdot W_{j,*},\qquad
     s_{1j}=a_j+\alpha b_j,\quad s_{2j}=a_j-\beta b_j .
$$
Here $s$ denotes the five remaining normalized squares. They vary projectively on a curve in the hyperplane $\sum w_e s_e=0$, where $w_{ij}=m_i m_j$. The inertia equation determines $s_{34}$ from $a_3,a_4$. If $b_3=b_4=0$ generically then the curve lies on that entire projective line, and a generic point there has nondegenerate Gram block on $W_3,W_4$. Indeed the determinant $a_3a_4-(a_3+a_4-s_{34})^2/4$ is not identically zero by setting $a_3=0$. Otherwise $u_*$ and one $W_{j,*}$ span a nondegenerate plane. Thus we can use the moving-frame valuation and time scaling $h=z^\gamma$ as in [surface-disjoint.md](surface-disjoint.md), including on the rank-two locus.

## Natural time scale

For $h=1$, $u_0=A u_*$ for $A=c\eta+d/\eta$, $\eta=e^{i\omega\tau}$, $c+d=1$, $\omega^2=m/B^3$, as long as $u_*\ne0$. The two $W_j$ follow affine lines. The functions $a_j(\tau)=W_j^2,\ b_j(\tau)=2u_*\cdot W_j$ are polynomials. Equation (2) in the earlier single-zero argument requires a zero of one of the four crossing squares as a function of $A$ at a finite nonzero target to be shared, with reciprocal contributions cancelling there. Indeed at a simple crossing the third derivative of the reciprocal gives pole order $7/2$ against at most $5/2$ on the force side. At a repeated root the leading coefficient differs by a factor two. This comparison is made in the two independent variables $\tau,\eta$ as in that proof.

Suppose some $a_j b_j\ne0$. Its two targets are $-a_j/(\alpha b_j)$ and $a_j/(\beta b_j)$. Thus both columns must have nonzero $a_j b_j$ and their sets of targets agree. They cannot agree in reversed order since $\alpha\ne\beta$. For each of the two shared targets cancellation requires the square ratio to equal the square of the mass-weight ratio. Therefore the entire component must lie on the line
$$
              s_{13}=\kappa s_{14},\qquad
              s_{23}=\kappa s_{24},\qquad
                 \kappa=(m_3/m_4)^2.                             \tag{1}
$$

If neither column has nonzero $a_j b_j$, we can take these identities to hold identically in the two variables. Otherwise the preceding argument applies to a nearby point of the leading motion and forces (1) back at the initial point by continuation. Both $a_j$ cannot vanish by inertia and $s_{34}\ne0$. If $a_3=0,b_4=0$ up to exchange, the 13 and 23 squares are nonzero multiples of $b_3 A$ with opposite real factors. They cannot cancel reciprocally. Any zero of $A$ in the torus gives the simple pole mismatch. Otherwise $A$ is a single exponential and these two reciprocals are in its nonsquare class. They are independent from the other three terms, which do not involve $\eta$. Put $F_*$ equal to the sum of the weighted 13 and 23 reciprocals. The projected equation is
$$
       2(\partial^3+\omega^2\partial)F_*
            =\omega^2[-F_*'-2(A'/A)F_*] .
$$
This follows from the relative force contractions $\mu u\cdot R=-F_*/2$, $\mu u'\cdot R=-(A'/A)F_*/2$ in that class. Divide by $F_*$ and take the rational limit as $\tau\to\infty$, using $b_3'/b_3\to0$. With $\lambda=A'/A=\pm i\omega$ the two coefficients are $3\lambda^3/4$ and $3\lambda^3/2$, impossible.

Finally if $b_3=b_4=0$ at the generic initial point, then $u_*=0$ by the nondegenerate block on $W_3,W_4$. The leading $u_0$ is affine in a fixed null direction times $\sin(\omega\tau)$ if it has nonzero initial velocity. In that event in the independent exponential coordinates one applies the same target argument at a nearby leading point where some $b_j$ is nonzero, because no nonzero null direction is orthogonal to both $W_j$ initially. It gives (1), impossible generically on the line $b_3=b_4=0$. Hence $u_0$ vanishes identically. The remaining reciprocal sum then satisfies $F_0'''+\omega^2F_0'=0$, so is entire and constant by boundedness at infinity. No nonempty reciprocal subsum vanishes generically on the initial line. Indeed the three distinct linear forms $a_3,a_4,s_{34}$ have separate zeros and each repeated pair has unequal positive weights. Thus all squared distances of the affine lines are constant by passage to infinity. Their leading velocities vanish by the nondegenerate plane argument. The scaled position $z(q_2-q_1)$ has zero reduction but the physical vector $q_2-q_1$ has order at most zero since its square is a unit. Differentiation now increases every vector order strictly. To see this, the leading logarithmic scale derivative and residue derivation vanish because all normalized position velocities vanish, and the reduced skew frame rate kills the nondegenerate plane. This contradicts the physical equation $(q_2-q_1)''=-m(q_2-q_1)/r_{12}^3+O(z^2)$.

## Faster scaling

If $\gamma>0$, the leading positions follow affine lines and the radial identity gives $F_0'''=0$. The remaining reciprocal sum is constant by boundedness at infinity. Group varying squared lengths by proportionality. Each group cancels reciprocally, since distinct nonsquare classes separate and rational simple poles occur only within proportional groups. Each varying group therefore has at least two members, and each two-member group has nonzero weighted square sum since its two lengths have negative real ratio.

The five squares cannot all be proportional as time functions. That would give zero derivation on the residue field, and the acceleration matrix $(S-\sigma)(S-(1+\gamma)\sigma)$ would kill a nondegenerate plane. Here $S$ is the scaled skew frame rate, $\sigma=(h\delta z/z)_0$. Both would vanish, contrary to normalization. The same applies if every square is constant.

With a single varying group, it must therefore have size three. Indeed a pair cannot also have zero weighted square sum, and a four-member group would leave a singleton of nonzero square. A triple $J$ has both weighted square sum and weighted reciprocal sum zero. Its initial ratios have only finitely many choices, by the quartic below. The remaining pair has zero weighted square sum separately. Thus the five initial squared lengths lie on one of finitely many projective lines. With two varying groups, sizes three and two leaving no constant edge are impossible, since the nonzero weighted square sum of the pair would force proportionality. The only remaining case has sizes two and two with a singleton. Here each pair has a prescribed ratio, and inertia determines the fifth coordinate. Again the squared lengths lie on a projective line. These line restrictions hold all along the leading affine motion, since each proportionality or ratio used to obtain them is constant in time.

On any such line the determinant of the three-vector Gram matrix defines a binary cubic. In coordinates
$$
       (a,b,c,d,e)=(s_{13},s_{14},s_{23},s_{24},s_{34})
$$
the cubic, up to a nonzero scalar, is
$$
          -b(a-c)^2-a(b-d)^2+(a+b-e)(a-c)(b-d).
$$
If it has three distinct projective roots, no nonconstant leading motion along that line is possible. In fact the affine position lines give a Gram determinant which is a polynomial square, the square of their coordinate determinant. The two coordinates of the pencil are polynomials of degree at most two. Homogenize them to degree two on a projective line. If they have a common factor, a nonconstant map can have only one common linear factor. The remaining map of degree one takes the three target roots at distinct points, at most one of which can be cancelled by that common factor. If they have no common factor, the map has degree two and all three roots would have to be branch values, whereas its total ramification is two. Either case contradicts the square identity.

For generic masses the cubic on every candidate line has distinct roots, except precisely the line (1). Here is the finite calculation. For a varying triple $i,j,k$ use its weighted squares proportional to $1,t,-1-t$. The remaining two weighted squares are opposite. The reciprocal cancellation requires
$$
   (A-B-C)^2-4BC=0,\quad
   A=w_i^3 t(-1-t),\quad B=w_j^3(-1-t),\quad C=w_k^3t .
$$
This is a quartic with nonzero leading coefficient. For the associated pencil the binary cubic discriminant is a polynomial of degree at most six in $t$, by homogeneity of the determinant and its discriminant. For each of the ten choices its resultant with the quartic is nonzero at $(m_1,m_2,m_3,m_4)=(2,3,5,7)$. For two cancelling pairs, take one pair's squares proportional to their squared weights, likewise the second, and use inertia to eliminate the singleton. All fifteen cubics have nonzero discriminant at these masses except the pairs $13,14$ and $23,24$ with singleton 34, which give exactly (1). See [check_surface_single.py](check_surface_single.py). The tests of nonidentity apply at algebraically independent mass ratios. Thus every remaining component with a single homogeneous zero must map to (1).

## Connectedness eliminates the exceptional line

In the full projective space of six squared lengths, write $L_{12}$ for (1) with $s_{12}=0$ and the inertia equation at infinity. These lines for different exceptional edges are pairwise disjoint, and each is disjoint from every conic in signed lengths with three homogeneous zeros other than a star of zeros, in the following precise sense.

If $s_{14},s_{24}$ are both nonzero on $L_{12}$, only $s_{34}$ can vanish in addition to 12. Then $s_{14}/s_{24}=-m_2/m_1$, whereas membership of $L_{34}$ requires a positive real ratio. If $s_{14}=0$, the zero edges are exactly $12,13,14$. The two nonzero squares $23,24$ have positive ratio and $34$ has opposite ratio by inertia. Membership of the line for exception 13 or 14 would require one of the former squares to have positive ratio to 34. The same argument works if $s_{24}=0$. No other zero set occurs. This proves the incidence claims, since a conic with three fixed zero indices can meet the line only at a point having those three zeros.

The hyperplane section of the projective irreducible surface by the infinity hyperplane is connected. One proof pulls it back to a smooth resolution of the normalization. The hyperplane pullback is nef with positive square. If the support downstairs disconnected into two nonempty parts, their disjoint pullbacks would each have positive square by intersection with the full pullback and the projection formula, contrary to the Hodge index theorem. Its image under squaring is therefore also connected.

By [the adjacent two-zero exclusion](surface-mixed-adjacent.md), [the disjoint two-zero exclusion](surface-disjoint.md) and [the zero-star exclusion](surface-star.md), all other possible image components are disjoint from the line just found. If any such line occurs, the entire infinity section must therefore map to the same line. On every divisor above infinity the physical length $r_{12}$ then tends to the unit $m_1m_2/U$. It has no pole in the affine chart either. Thus it is a regular function on a normal projective model, necessarily constant. On the real orbit positivity gives $U>m_1m_2/r_{12}$, a contradiction.
