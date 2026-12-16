# Independent review of transverse replication and a split-row refinement

I verified Stack+ packet **781e52c096725e2bfd26a6c223ab0052e090024196dc981aaf8ca964aaa91b01**. The SHA-256 of the manuscript at review was **b36d6c9991b92ed8394487fd3a655a95f2831c11e9ef4802e945ba084d561d07**.

**Decision.** Section 3 passes as written. Under the same hypotheses one can improve the sufficient dimensionless threshold in the paper from $2^{-49}$ to $2^{-24}$ by splitting the two rows with reflection positivity. The improved constants and proof are given below. Neither version proves smallness in the Wilson theory.

## Check of the submitted argument

For a word with positive time buffer $\epsilon$, the common spatial translations have a holomorphic continuation on $|\operatorname{Im} z|<\epsilon$ by the joint cone inequality and the factor $\exp(-\epsilon H)$. If a test vector is orthogonal to every translated word far enough on one side of a plane, the scalar translation functions vanish on an interval. Uniqueness and totality give the full test space. Reflections across different coordinate axes commute, so the two exterior words stay on the same transverse side regardless of the parity of the replicated slabs. Their transverse width, padding and internal separation are fixed, and their mutual distances grow as the number of slabs tends to infinity. Under the stated slab bound the constants can depend on the testing vector. For the positive operator $A=S^*S$ and unit $\xi$,
\[
 \|S\xi\|^{2n}\le\langle\xi,A^n\xi\rangle
       \le C_\xi\langle(\vartheta W_n)W_n\rangle^{1/2}.
\]
Taking roots at each fixed $\xi$ before its supremum gives the required $\liminf$. No limit interchange with individual approximating test vectors is used.

For the momentum density a time reflection negates its $0$ index. The reflected union duplicates that sign. Spatial reflection leaves the two tensor indices fixed. Transverse duplication of a pair and the signed original single-word replication agree with the paper's row positions. The pair operator $C_h$ is self-adjoint by the two time signs. Its vacuum spectral measure is a probability supported in $[-\|C_h\|,\|C_h\|]$. The sequence of interest consists of square roots of its $L^{2n}$ norms and thus increases to the square root of its essential maximum in absolute value. The vacuum measure need not see the full operator norm of $C_h$. Removing padding to unit width, cutting in the transverse direction for the vacuum expectation and using the mass bound on the other three blocks gives the claimed large-$h$ decay.

For the submitted tilt in the small-$|s|$ case, $p/h\ge\sqrt{1/4-1/25}$ makes the minimum absolute displacement larger than $1/5$. Its maximum is bounded by $13/15$. The large-$|s|$ case is immediate with $u=0$. Thus the four offsets in one cell have gaps at least $1/10$ and the adjacent cells have gaps at least $2-26/15-1/10=1/6$, in units of $h$ before normalization. The vector norm is at most $\sqrt{2.01}<3/2$. With $8n$ single factors this gives the square after the $1/(4n)$ root. The converse tilt $(e_0+e_2)/\sqrt2$ orders all $4n$ points at spacing $h/\sqrt2$ and preserves the orthogonality of tensor labels.

## A sharper pair estimate

Let $S=S_h(V(0)V'(y))$ with orthogonal unit tensor contractions as in the paper, and take
\[
 \frac{67}{100}h\le |y|\le\frac{68}{100}h .
\]
Then
\[
                 \|S\|\le X(h/5)^2 .
\]

Rotate the spatial frame so $y=h(s e_0+P e_1)$ with $P\ge0$. Write $a=|s|$ and $\gamma=2/5$. If $a\ge\gamma$, order the two insertions in the original time direction. Their distance in time is at least $2h/5$ and the smaller outer padding is at least $0.32h>h/5$. This proves the bound in this case.

Assume $a<\gamma$. Then $P^2\ge(67/100)^2-(2/5)^2>0.288$. Take the reflection plane $x_1=Ph/2$, with the $V$ row on its left. There are $2n$ slab centers, at times $2kh$ after translating, $k=0,\ldots,2n-1$. The $V$ insertions are at $2kh\,e_0$ and the $V'$ insertions at $h((2k+\sigma_k s)e_0+P e_1)$, with $\sigma_k=\pm1$ according to the slab reflection. In each row all tensor labels are orthogonal contractions, including the time-reflected labels. A spatial reflection replaces $x_1$ by $Ph-x_1$ and acts on the tensor arguments by the associated linear isometry. Subsequent frame rotations preserve the same class of contractions.

Place both exterior words on the left of the plane. Use the total family of testing vectors described below. Each summand of $\langle\xi,(S^*S)^n\xi\rangle$ splits into $L_n$ containing the $V$ row and the two end words, and $R_n$ containing the $V'$ row. Reflection positivity gives
\[
 |\langle L_n R_n\rangle|
 \le \langle(\vartheta L_n)L_n\rangle^{1/2}
          \langle(\vartheta R_n)R_n\rangle^{1/2}.
\]
Each reflected union now has $4n$ stress insertions apart from any end words. This use of two different tilted directions for two scalar correlations requires no joint ordering of the two reflected unions.

Read the left correlation along $u=(e_0+e_1/P)/N$, where $N^2=1+P^{-2}$. In units of $h/N$ the $4n$ stress positions project to $2k+\delta$ for $\delta=0,1$. Hence the spacing in units of $h$ is $1/N>\gamma$. For the right correlation put $c=1-a$ and use $u'=(e_0+c e_1/P)/N'$ where $(N')^2=1+c^2/P^2$. In units of $h/N'$ the positions project to
\[
                  2k+\sigma_k s+\delta c,\qquad \delta=0,1 .
\]
The gap within a cell is $c$. Between neighboring cells it is at least $2-2a-c=c$ for either sign. The normalized gap satisfies
\[
 \left(\frac{c}{N'}\right)^{-2}=c^{-2}+P^{-2}
        < (3/5)^{-2}+0.288^{-1}=(2/5)^{-2}.
\]
Thus all central insertions can be padded individually by $h/5$ on each side. The empty intervals yield contractions, including any heat at the outer ends by vacuum invariance.

To justify the exterior controls, start with any positive-time point word. Translate in $x_1$ far enough to put all its points strictly to the left of $Ph/2$. Now apply a positive time translation $T$. Write the coordinates of a point before the latter translation as $(t,x_1,\ldots)$ with $t>0$. The lower end slab boundary is at $-h$, the upper one at $(4n-1)h$. Up to the choice of the reflected end, the two end words have point times $-h-t-T$ and $(4n-1)h+t+T$. Their transverse copies have $x_1$ equal to $z=x_1$ or $z=Ph-x_1$. All projected positions before dividing by $N$ thus have the form of the corresponding end time plus $z/P$. Choose $T$ so large that
\[
              T>3Nh+\max_{z}|z|/P
\]
over the word and its transverse image. The entire lower group then projects below $-3h$, the upper group above $(4n-1)h/N+3h$. The central left row runs from zero to $(4n-1)h/N$. These inequalities remain valid for a finite linear combination with different choices of words and shifts for each term. The two end groups can use separate slabs with, for instance, padding $h$ each. Within a group all positions are separated since the original points are distinct and the transverse copies lie strictly on the opposite side. After translation of the entire upper group, their widths, mutual distances and labels are independent of $n$. Their norms are bounded by the slab hypothesis for the direction $u$. The product of these bounds is allowed to depend on the exterior words.

The translated exterior family is total. If $\eta$ is orthogonal to it, fix a word and a spatial shift sufficiently far to the left. The matrix element against $\eta$ of the positive-time translate vanishes for all sufficiently large $T$. Holomorphy of $\exp(-TH)$ in the right half-plane and continuity at zero imply vanishing also at $T=0$. Now use the buffered spatial holomorphy argument above to remove the spatial shift. This proves density without requiring uniform bounds as the shifts vary.

The right squared norm in reflection positivity is bounded by $X(h/5)^{4n}$ and the left by a fixed constant times this same power. Taking square roots, summing the finitely many terms of the fixed test vector and applying positivity gives
\[
        \|S\xi\|^{2n}\le C_\xi X(h/5)^{4n}
\]
for each unit vector in the translated span. Taking $2n$-th roots and using density proves the sharper pair estimate.

## The rescaled recurrence

Use the same skew rotation $A$ from the Ward identity proof. Choose the derivative of the radial cutoff supported in the new annulus. The angular average of $|An|$ on the unit three-sphere is $2/3$ since the squared radius in a fixed two-plane is uniform on $[0,1]$ by polar integration in two orthogonal planes. Retaining this factor in the angular flux gives
\[
 X(h)\le \frac{4\pi^2}{3}(0.68)^4h^4 X(h/5)^2
             \le 3 h^4 X(h/5)^2 .
\]

Set $\lambda=6/5$ and $\tau=4/(\lambda^2-\lambda^{-2})$. Opposite boosts along a spatial unit vector $w$, with rapidities $\pm\log\lambda$, give the norm bound $\tau B(h/\lambda)$ on the padded combination $T_{00}+T(w,w)$. This follows by subtracting the two transformed momentum components along $w$ and using the lower bound $H/\lambda$ on the boosted energy. The argument can first be made on bounded energies as in the paper. For $u=(u_0,a)$ and $v=(v_0,b)$ real and orthonormal, the Wick-rotated contraction is, up to a common sign,
\[
                iJ(u_0 b+v_0 a)-T(a,b)-(a\cdot b)T_{00}.
\]
The mixed part costs at most $|u_0 b+v_0 a| B(h/\lambda)$ by spatial rotations and monotonicity. The spatial matrix $(ab^\top+ba^\top)/2$ has trace $a\cdot b$ and eigenvalues $(a\cdot b\pm |a||b|)/2$ besides a zero. Its trace norm is $|a||b|$, so summing the diagonal boost bounds costs at most $\tau|a||b|B(h/\lambda)$. Since
\[
           |u_0 b+v_0 a|^2+|a|^2|b|^2=1-3u_0^2v_0^2\le1,
\]
Cauchy–Schwarz gives $X(h)\le\sqrt{1+\tau^2}B(h/\lambda)$.

Now take $Y(t)=3\cdot5^8 t^4 X(t)$. The inequalities yield
\[
 Y(5t)\le Y(t)^2,\qquad
 Y(\lambda h)\le 3\cdot5^8\lambda^4\sqrt{1+\tau^2}\,h^4B(h)
                <3\cdot5^8\cdot12\, h^4 B(h)
\]
when $B(h)>0$, with the zero case immediate. Since $3\cdot5^8\cdot12<2^{24}$, the sufficient threshold can be replaced by $2^{-24}$. The paper's separate bounded-energy argument is still required for spectral exclusion.

## Tests and physical scope

The independent exact controls below passed 4476 adjacent-cell checks for the pinned version and 1604 for the refinement. The worst-case $P$ in the sharpened version is essential. Dropping the lower annulus radius to $0.60h$ gives $P^2$ approaching $0.20$ as $a\uparrow 2/5$, and the last projected lower bound on the right would fail. Finite checks alone provide no uniform-in-word-length or cutoff limit. For an actual Wilson implementation one must identify the continuum normalized stress in the chosen phase and bound the full row words at fixed physical $h$ by constants exponential in their length. A small density of defective plaquettes alone cannot control arbitrarily high normalized stress moments.

```python
"""Projected gap controls for the submitted and strengthened rotations."""
from fractions import Fraction as F
from itertools import product


def original():
    count = 0
    r = 60
    for si, pi in product(range(-40,41),range(41)):
        if 30**2 <= si**2+pi**2 <= 40**2:
            u = int(abs(si) < 12)
            norm2 = 101+100*u
            for sig in product((-1,1), repeat=2):
                pts = sorted(2*r*k + d*6 + e*(sig[k]*si+u*pi)
                             for k,d,e in product(range(2),repeat=3))
                gap = min(b-a for a,b in zip(pts,pts[1:]))
                assert 25600*gap**2 > norm2*r*r
                count += 1
    print(count, "independent two-cell signs and projected-gap samples passed")


def split():
    gamma = F(2,5)
    p2 = F(67,100)**2 - gamma**2
    assert p2 > F(288,1000)
    for i in range(401):
        a = F(i,1000)
        c = 1-a
        for sig in product((-1,1), repeat=2):
            pts = sorted(2*k + d*c + sig[k]*a for k,d in
                         product(range(2), repeat=2))
            gap = min(b-x for x,b in zip(pts,pts[1:]))
            assert gap == c and gap**2 > gamma**2*(1+c*c/p2)
    assert F(1) > gamma**2*(1+1/p2)
    lam = F(6,5)
    tau = F(4)/(lam**2-lam**-2)
    assert lam**8*(1+tau**2) < 12**2
    assert F(4,3)*F(22,7)**2*F(68,100)**4 < 3
    assert 3*5**8*12 < 2**24
    print("1604 split-row samples and the refined threshold passed")


if __name__ == "__main__":
    original()
    split()

```
