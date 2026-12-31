# A restriction on a two-dimensional equal-mass distance closure

Assume the equal-mass local pole exclusions of [the distance-curve argument](equal.md). Let the reduced phase field have transcendence degree two, with signed distances also of degree two and the former field finite over the latter. Work on a projective normal model carrying a morphism to the projective signed distance closure, for example its normalization in the finite phase field. The time derivative defines a rational vector field. Its one-dimensional foliation is obtained locally by dividing both components by their common scalar factors, including common poles.

**Claim.** Every divisor mapping onto a curve of the hyperplane section at infinity is invariant under this foliation. More precisely, if $x=0$ defines such a divisor at a generic smooth point and $y$ is any regular local coordinate on the divisor, then
$$
            \operatorname{ord}_D(\delta y)
                \le \operatorname{ord}_D(\delta x/x).
$$
After multiplication of $\delta$ by the power of $x$ making the tangential coefficient a unit, it induces a nonzero derivation on the residue field. Some ratio of signed distances has nonzero derivative there.

To see this, suppose the reverse strict inequality holds. At a generic point the desingularized vector field is transverse to $x=0$. Equivalently $(\delta y)/(\delta x)$ is regular there, and $dy/dx=(\delta y)/(\delta x)$ has a holomorphic solution through each generic point. Restrict all reduced data to such an arc. They are meromorphic in $x$, with physical derivative $(\delta x)d/dx$. The normal parameter $x$ and a reciprocal maximal length differ by a unit and a finite power, so the exact order rules and moving-frame arguments on a curve apply. A finite cover may be used to take the square roots in the frame. The identities for inertia, potential, the angular invariant and the differential equations all persist. Positivity used in the local arguments is positivity of the fixed constants on the original real trajectory, not positivity of values on the new arc.

There must be at least three nonzero normalized lengths at such a generic point. If only two remained, their squared ratio would be fixed by inertia, giving a single projective point up to finitely many signs. At six nonzero lengths the potential would tend to zero. At five, or three, the local exclusions in the proof map already give a contradiction. With four maximal edges the only local outcome for equal masses is the coinciding-center case with equal limiting frequency squares. In that case $w_* =0$ and the two bounded relative vectors $u,v$ in the scaled frame are independent null vectors. The four limiting crossing squares are proportional to $(1,-1,-1,1)$, from
$$
             (z^2 l_{ed}^2)_0=ed\,(u_*\cdot v_*)/2 .
$$
Thus the corresponding projective signed point again belongs to a finite set. It cannot be generic on an image curve. This proves the claim.

For the last assertion, the ratios of the signed distances generate a nonconstant subfield on this image. At least one varying ratio has nonzero derivative under the nonzero residue derivation, since the residue field is a one-variable function field over the complex numbers and the characteristic is zero.

This is a tangency condition, not an elimination of invariant divisors. A family of reduced states approaching an invariant divisor can move nontrivially along that divisor at leading order. The ordinary one-parameter Puiseux test above does not analyze those tangential motions.

## Additional checks on the two possible three-edge stars

* For a star of **three zero homogeneous lengths**, the finite-field rank certificate in [the surface-star proof](surface-star.md) also works with all four masses one. [check_surface_equal.py](check_surface_equal.py) reuses the polynomial operations there, changing only the masses and selection of the projective point. At the prime 8191 take the leading Gram entries $G_{12}=1,G_{13}=9,G_{23}=-10$. The four pencil roots are $0,3632,6053,6697$, with square-elimination rows $(6783,4173),(3926,1967)$. The three absent-force tests each have rank 24 of 24, the shrinking-force test rank 56 of 56, and the unit test rank 1216 of 1216. For these **fixed masses**, a full-rank minor at a single specialization of the variable Gram ratio proves nonvanishing at the generic point of the conic. No algebraic independence of the masses is used in this specialization.
* For a star of **three nonzero homogeneous lengths** whose complementary triangle consists of physical units, [the inner-triple note](surface-inner.md) gives a separate obstruction. It treats the natural moving-residue case through a three-body differential-field lemma and examines faster clocks separately. This argument is supplementary and is not needed in the one-dimensional exclusion.
