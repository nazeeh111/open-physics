# Bounded review of the vertical commutator argument

I read Stack+ packet
f3c8ce8c37286c7492671aefc7e0e1d1a7144c0097c865da0502809d4383f702.
The manifest verified with --current, and independent SHA-256 checks matched
work/channel14/vertical-price.md, work/channel14/charged-star.md,
work/channel14/many-charges.md and work/reviews/requirements.md.
The thermal specialist reviewed the argument separately from its author.
This was an independent mathematical audit within the existing team,
with the project goals in context.

I found no blocking flaw for a product irreducible on the specified finite graph.
The target is a price proportional to the number of charged vertices with a
nonloop edge. The proof gives no energy separation for the neutral sector
and no identification of a physical mass threshold.

## Transform, projection and scalar bottom

With Fourier kernel exp(−i p·u), multiplication by u becomes i∂p.
Thus the endpoint −i dρ(u) contributes +dρ∂p.
Differentiating the equivariance identity in the contracted p coordinate
kills the p rotation. Its coefficient derivative is [e_a,e_a] and its
contraction with the p Hessian is skew against symmetric. The incoming
link derivative uses −Ad(U)b. In the product Y_b B_b the derivative of
Ad(U⁻¹)b along exp(sb)U vanishes. The integrated cross term of
½‖Y−B‖² is exactly +Re〈F,YBF〉. Both endpoint signs and the
interpolation in θ check out.

Orbital root mean square decreases Q_* because the fields transform by
orthogonal source rotations. The same argument for H₀ identifies the
scalar bottom using invariant tests. In expanding this step one can
regularize the norm with sqrt(δ²+‖f‖²)−δ so the support stays compact.
The Fourier transforms of smooth compact tests can be cut off in the
noncompact variables with convergence of the forms. Isolated vertices
do not require existence of a ground eigenfunction for the infimum argument.

Dropping only p_B retains the entire potential. The product Gaussian trial
on p_B has zero mixed derivative integral and adds kinetic energy bounded
by a constant times the number of incident ends, plus the Gaussian mass
cost. Its normalization leaves V unchanged regardless of its strength
or sign. In the other direction, use the **real** projection onto F/r
in the realification of the p_B fiber. The projected coefficient is the
reduced derivative of r because the omitted translations integrate to zero.
Every vertical combination at a counted center annihilates this coefficient
vector, since all its neighboring momenta were dropped and r is gauge
invariant. Cauchy across ends gives the row bound 2D after summing over
sites and generators. This yields controls of the discarded vertical
energy and central p mass by C(Δ+k), independently of V. The pointwise
modulus estimate separately controls the weighted phase energy by 4DΔ.

## Moving gauge path and displacement

The source and target additive signs for X are respectively −b and
+Ad(U⁻¹)b. In the moving frame an incoming edge gives +Ad(U)b
at its other endpoint. A loop adds 2I−Ad(U)−Ad(U⁻¹) to M.
The auxiliary t variable prevents any need to invert an adjacency map.
The bracket residual is (0,−Ad(h)C_M,−[b,c]). Further brackets
generate the ideal spanned by nonconstant iterates of ad on C_M.
A positive symmetric derivation on an ideal is impossible by taking
the derivative of preservation of the negative Killing form.
The finite family of short center-returning paths and the parameter
implicit function argument give uniform controls by compactness.
The parameter lies in the compact set of ideal-preserving symmetric
operators with bounds I and 2D. It need not be restricted to realizable
link matrices in applying the local implicit function theorem.

After pulling scalar derivative norms back by the gauge transformation,
the integral remains over the initial links. This is important because
the path itself depends on those links. For fixed links, differentiating
the path in y costs O(|g−1|) since its endpoint dependence on y is
through (Ad(g)−I)y. The full change of (y,z) has block triangular
derivative with identity on z. Uniform closeness of the y derivative
to one fixed orthogonal map gives injectivity on the convex ball and
Jacobian at least 2^(−dim G). There is no volume power in the constant.

A bad path costs at least half its initial modulus in total variation,
so the initial squared mass there is controlled by four times the squared
variation integral. On good paths the initial squared modulus is bounded
by four times the moving squared modulus. The weighted phase argument
therefore applies on the entire good set, with initial zeros harmless.
On the complement, retaining the upper bound C min(1,r²λ) before
averaging the representation displacement cancels the corresponding
factor in the lower bound. The small-ball Taylor estimate uses
‖dρ(b)‖≤√λ |b| and isotropy. Integration by parts controls the
Fourier operator norm by C/(λr²) on the far range. A smaller fixed
fraction of the ball handles the compact intermediate interval if the
radial bump is chosen strictly positive near zero. The parameter order
R large, η small, r small, then summation is valid.

## Independent finite checks

Run python3 work/thermal16/vertical_form_check.py. Exact rational
arithmetic checked 64 SO(3) moving-frame combinations on a graph
with parallel edges of both orientations and two loops, full rank
nine in the lifted algebra, nine rotation contractions and 125 fiber
projection cases. These checks support the signs and the proof's
linear algebra. The general argument above is needed for arbitrary
semisimple groups and the graph-independent constants.
