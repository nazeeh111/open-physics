# Horizon coupling audit

I verified Stack+ packet 63aad2177d210040e42f69c9c9cf96cb5da76b8978630743c08c237f85a5d53a at workspace root and checked work/channel14/horizonplus.md at SHA-256 a9e02e499fd36e73b6731825e1f9e6f4e37c58fe91c2d7e9bd607b6fb422d27e. The stated bound passes at fixed parameters. A shorter argument improves the exponent and a gauge-orbit coupling further improves it on the required additive test space.

## The proposed comparison

The gauge fixing on each open time path is a triangular Haar substitution. Its two endpoint frames may differ. Integrating either untouched arc retains a strictly positive boundary weight invariant under independent endpoint vertex actions. The comparison never sets the holonomy around a complete circle to identity. Spatial derivatives transform isometrically for a bi-invariant metric. The two complementary gaps in the question suffice.

For the author's proof, let V_j be the mean true variance over the j-th site conditional on every other site. The prefix and two starts determine a sigma field A_i. Future marginals are correct given both starts, even if starts coincide. Thus for the i-th martingale increment d_i,

   2 ||d_i||² = E |E[F(X)−F(Y) | A_i]|².

The no-reset subtransition is bounded by (1−α²/2)Q, and the joint subtransition by 2α⁻² times the product of two rows from X's predecessor. The missing next transition costs at most the same-row likelihood comparison α⁻² after normalizing the one-site resampling. This last comparison is one factor, since the normalizer is an average of the same likelihood. Conditional iid resampling then contributes 2 V_j. A missing predecessor at i=0 is harmless because the same initial law is used twice. At the last site there is no next factor. Summing the square-root weights gives 1+4/α² and the bound 50α⁻⁸. The single-node Haar comparison costs α⁻³ by the three affected action families, including exterior terms averaged with positive weights. This proves the stated lower bound γ_G α¹¹/50.

## A shorter comparison

One can take reset probability α and use conditional Cauchy before the hybrid comparison. Write

   Δ_j = F(X_{≤j},Y_{>j}) − F(X_{<j},Y_{≥j}).

The event of no reset through j has probability (1−α)^{j−i} conditional on A_i. On its complement Δ_j vanishes. Consequently

   √2 ||d_i|| ≤ Σ_{j≥i} (1−α)^{(j−i)/2} ||Δ_j||₂.

Let R be a uniform upper bound on row ratios. Subtract the true conditional mean of F over site j at the hybrid exterior and split the square with factor two. For the second path one transition into Y_j is compared with the transition from X_{j−1}. For the first path one transition out to Y_{j+1} is compared with the transition from X_j. In each comparison all earlier or later unused variables integrate out under the original coupling. Future Y transitions stay correct conditional on both pasts. Each path marginal costs at most R and hence E|Δ_j|² ≤ 4 R V_j. The missing factors at the ends cost one. Young's inequality with the geometric sum at most 2/α yields

   Var F ≤ 8 R α⁻² Σ_j V_j.

In particular generic rows give R=α⁻² and total constant 8α⁻⁴, without changing the stated nodewise argument. This proof works for arbitrary path tests.

## Wilson-specific improvements

For the untwisted unweighted Wilson law the backward measures ν_j are invariant under vertex rotations, separately on each slice in the pair. Each link has distinct endpoints and therefore Haar marginal. In the chosen normalized representation the integral of a link matrix is projection onto invariant vectors, with nonnegative pairing against each group element. Jensen gives 1 ≤ Z_j(x) ≤ exp(βD) for the row normalizer of exp(β⟨x,y⟩) against ν_j. Thus α ≤ Q_j/ν_j ≤ α⁻¹ᐟ² and R=α⁻³ᐟ². The lower row bound comes from the pointwise minimum and the upper bound on Z. The same Jensen argument applies to the kinetic action against the integrated complementary endpoint measure or by averaging the independent outer temporal links. Its oscillation ratio is at most exp(βD)=α⁻¹ᐟ².

At an interior node first retain the two fixed kinetic neighbors and drop the D spatial plaquettes. The reference is a product over links with one-link density oscillation at most exp(4β), so the inverse Poincaré constant is at most exp(4β)/γ_G. Restoring the spatial action costs α⁻¹. At an endpoint the retained single neighbor costs exp(2β) and the removed terms cost α⁻³ᐟ² by the preceding paragraph. Since D≥2, one bound valid at every node is exp(2β)α⁻³ᐟ²/γ_G. Here γ_G is the spectral gap for Haar on one link. Together these bounds give

   λ_sp ≥ γ_G exp(−2β) α⁵ / 8

for all path functions. Both this bound and the improvement below require the actual gauge-invariant exterior and the stated Wilson link geometry. They need no assumptions on interior test bandwidth.

## Additional gain for the additive invariant space

Assume F=Σ_{j<K} f_j(X_j,X_{j+1}) with each f_j invariant under simultaneous vertex rotation of its two arguments. Set δ=exp(−βD)=√α and let A(x,z) be the Haar average over vertex rotations g of exp(β⟨x,g z⟩). Jensen again gives A≥1. Use a fresh Bernoulli δ at each transition until the first success J. At a success, draw a common z from ν_j. For each starting state b independently draw a frame g with density exp(β⟨b,g z⟩)/A(b,z) against Haar. Its next state is g z. The success subtransition into y has density

   δ exp(β⟨b,y⟩)/A(b,y)

relative to ν_j, by invariance and change of frame. This density is at most one and at most Q_j/ν_j since δ Z_j ≤ 1 ≤ A. Use independent residual rows on failure. After success the two states are related by h=g_Y g_X⁻¹. Continue X using its genuine rows and Y by applying h to that continuation. Equivariance makes both future marginals correct. No measurable choice of orbit representative is required.

Telescope only through j<J using the hybrid differences above. On J=j≤K one remaining term is

   R_j = f_{j−1}(X_{j−1},X_j) − f_{j−1}(X_{j−1},Y_j).

Indeed all later bond terms agree after the frame change. The surviving differences have E[1_{j<J}|Δ_j|²] ≤ 4α⁻³ᐟ² V_j by the full hybrid comparisons. For j=J<K choose an independent virtual next state W of law ν_{j+1}, followed by ordinary transitions, common to both hybrid paths. Their difference averaged over W is exactly R_j because the mean of f_j(x,W) is invariant on the orbit of x. Apply Jensen then split at the true one-site conditional mean. For the hybrid using X_j, the original prefix through j on success has sublaw bounded by the true prefix. For the hybrid using Y_j, the success subtransition is bounded by ν_j and hence by α⁻¹ Q_j from X_{j−1}. The replacement of the next row by ν_{j+1} costs at most α⁻¹ on either path. At j=K there is no virtual next variable. This proves

   E[1_{J=j}|R_j|²] ≤ 4α⁻² V_j.

Conditional Cauchy supplies factors (1−δ)^{(j−i)/2} for ordinary surviving terms and √δ (1−δ)^{(j−i−1)/2} for success terms, the latter only for j>i. Young's inequality gives

   Var F ≤ 2(2/δ)² (α⁻³ᐟ⁴+√δ α⁻¹)² Σ V_j
         = 32 α⁻⁵ᐟ² Σ V_j.

Thus λ_sp ≥ γ_G exp(−2β) α⁴/32 on the additive invariant space. The power is a finite-volume comparison. With D=6M and M growing as the inverse cube of the mesh at fixed physical side, this remains far below the required physical scale. No uniform spectral conclusion follows.

## Independent controls

work/trace-resume/horizon_coupling_check.py, SHA-256 426572fde65430acace690867a992a6ad2c7d0f117034fea1d61e7db4e185f83, uses three rational kinetic couplings on inhomogeneous four-state paths with a two-element frame action. It enumerated 25,344 exact coupled paths, 96 row checks and 1,536 virtual terminal averages. Both martingale conditional expectations, survival probabilities, telescoping, the two square budgets and the total variance bound pass. Omitting the terminal correction misses 4,608 nonzero terms. The larger reset without orbit averaging fails 24 row inequalities. The finite group checks only the probabilistic identities and does not test the connected-group differential inequality.


## Manuscript delta

The section “A bound uniform in the number of time steps” in work/channel14/spatial-dirichlet.tex at fec94a6d7211f8a76eea3ad315d58195d13fb0f1abe9a4772b1bb1f84c1eaa76 passes. The earlier conditional Cauchy comparison needs only row overlap, since survival to lag m has conditional probability at most (1−δ)^m. A meeting at the initial draw and the case δ=1 require no extra transition.

The “at least four vertices” hypothesis in the setup excludes parallel positive links with the same unordered endpoints in a spatial slice. Distinct slices carry independent vertex actions. For every pair of distinct links one may average the gauge at a vertex incident to precisely one of them. The centered trace difference vanishes under that average even if the representation contains a trivial component. Every single squared difference is at most 4, giving 4N after summing. Jensen on the minimum of the two log-likelihoods therefore gives the stated overlap exp(−β(N+√N)). This argument would need modification on a period-two spatial circle. Independent complementary time links give the needed frame invariance when the gap has only one intervening slice. The nodewise cost exp(β(3N+2)), row comparison exp(3βN) and inverse squared overlap exp(2β(N+√N)) combine into exp(β(8N+2√N+2)). The bound holds for the full gauge-invariant space. On additive tests the earlier orbit reset saves the term 2β√N at the cost of a factor four. The absolute scale remains exponential in the spatial volume.
