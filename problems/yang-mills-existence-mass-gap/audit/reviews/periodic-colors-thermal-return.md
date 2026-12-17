# Periodic color audit and a fixed compact spin strengthening

The thermal specialist verified Stack+ bb9f64b30181c3f5a8c141b62cef0266de2f6d822600798d166f79239242f270
with --current at the project root. I read periodic-colors.md at
SHA-256 15da0af9b97b9a8186f64b1af7b776cd81805659cd977c2481b73e242a7cc2c3.
The original normalization, Gaussian limit and bounded mark arguments
pass. A stronger example below removes the growing number of labels,
uses a fixed connected compact spin space with smooth strictly positive
nearest-neighbor weights, has an explicit polynomial softening, and
satisfies the short pressure comparison on the two-short-period tori.
It remains a scalar example with no gauge interaction.

## Original checks

With measure dξ/√(2π), a Fourier oscillator with eigenvalue x of the
spatial Laplacian plus the positive mass term has symmetric one-step
kernel exp(−cosh(ω)(ξ²+η²)/2+ξη), cosh(ω)=1+x/2.
The normalized Gaussian exp(−sinh(ω) ξ²/2) is a ground eigenfunction
of eigenvalue exp(−ω/2). Completing the square on Gaussian times
polynomials gives the higher eigenvalues exp(−(j+1/2)ω), by the
triangular action on the ordered degrees with successive ratio
exp(−ω). The polynomial span is dense. Hence log c equals
(Σω_k/2−h g)/N³ and is bounded independently of N for fixed g.
The covariance factor L^−3 h/(2 sinh ω_k) follows from rescaling
ξ by h^−1 and N^−3=(h/L)^3. Omitting opposite-time images first
would be unsafe near zero, but the packet retains them. In the
original version Nω_0→1 and the scaled thermal zero mode is O(L^−2).
All nonzero modes have Nω_k≥c|m| in centered integer labels m.
This gives the product and smeared covariance limits claimed there.
Monotone bracketing also handles noninteger normalized trace powers
after perturbation. A fixed extra shift probes Gibbs energies through
the ratio, whose limit exp(−gT) is strictly below one.

## One active label, only one scalar field

Keep just one active copy, and use the mass in lattice units

    μ = exp(−2gL)/N,     N=L/h.

Keep the same formula for c using this μ. The active partition on
the original spatial slice at time t is exp(−g t)W_L(t), with no
multiplicity. At t=L+T for bounded real T,
Nω_0=exp(−2gL)(1+O(μ²)), so its factor is asymptotic to
exp(2gL)/(1+T/L) as L grows. The nonzero product tends to the same
finite constant at L and L+T. Consequently log Z(L)=gL+O(1),
Z(L+T)/Z(L)→exp(−gT) even for signed fixed T, and the scalar branch
dominates. All fixed Gibbs exponential moments are bounded, without
concentration at zero. The log pressure grows at precisely the order
which the o(L) criterion excludes.

The larger zero mode must be removed from every chosen test,
not simply ignored. Take f_h(x)=(φ(x+h e_1)−φ(x))/h, periodically
sampled from a smooth real compactly supported φ. These are exact
zero-sum tests on every lattice. Smear as in the packet with h³ f_h
against h^−1 ξ. At bounded physical support and sufficiently large
L use periodization without overlap of the support. Their limit is
the massless field smeared with ∂₁φ. The common zero mode disappears
exactly, and all the other periodic covariance estimates apply since
Nω_k≥c|m| for m≠0. In particular discrete differences give rapidly
decreasing transforms uniformly on centered momentum grids. The
additional factor (exp(i p₁ h)−1)/h is bounded by |p₁|. The nonzero
small momenta are dominated by a constant times |p| in the smeared
integral. This works both on the diagonal and with the mesh removed
first at fixed L. The active probability tends to one in the large L
limit in either procedure. Products of the tests remain bounded.

Heat-translated one-particle wave functions have multiplier
i p₁ exp(−τ|p|)/√(2|p|) relative to the Fourier transform of φ.
It is nonzero almost everywhere. Orthogonality to the complex span
would force the product of this multiplier with any putative
orthogonal vector to vanish as a distribution, hence the vector is
zero. Density of the Weyl vectors follows by differentiating their
entire coherent-vector matrix elements in finitely many real smearing
parameters. Thus removing this exact finite-volume mode does not
destroy detection in the one massless infinite-volume vacuum.

## Fixed compact state space and logarithmic local costs

Use the circle with coordinate u in [0,1) and probability du. Use two
open arcs F=(1/2,1) and A=(0,1/2), ignoring their null endpoints.
On F take a fixed smooth nonnegative bump f, positive inside,
flat at the endpoints, with ∫ f^8 du=1. On A put
ξ=J(u)=tan(2πu−π/2) and set

    a(u)^8 = c J'(u) exp(−μ² J(u)²/2)/√(2π).

Extend both functions by zero. Define the edge weight K₀ to be
f(u)f(v) on F², a(u)a(v) exp(−(J(u)−J(v))²/2) on A², and zero
otherwise. It is smooth, since derivatives of the Gaussian difference
are bounded by polynomials in the diverging coordinates and the outer
Gaussian factors ensure flatness. It is positive definite as a kernel
by the Gaussian Fourier formula and a rank-one summand. Its product
over the eight edges incident at a site restores precisely the desired
site densities. The frozen transfer block has rank one with eigenvalue
one. The active block has the original Gaussian spectrum, equivalently
seen by equality of traces of all integer powers ≥2. The two-arc
representation only duplicates a null sector. All directions have
the same nearest-neighbor interaction.

Use the fully positive edge weight

    K_ε(u,v)=K₀(u,v)+ε exp(cos(2π(u−v))−1),   ε=μ^24.

Every Fourier coefficient of the added kernel is positive by the
exponential series, so the transfer is positive in every direction,
with strictly positive continuous entries. The magnetic multipliers
are now strictly positive too. The local log cost is O(1+log(1/μ))
uniformly on the circle since sup K₀≤C μ^−1/2. Along L≤C log(1/h)
this is logarithmic in 1/h. For each fixed L it has logarithmic
growth as well. No uniform derivative bound in the regulator is claimed.
## Uniform control of the perturbation

For a periodic rectangle at fixed parameters write V for its site count,
D for a set of deleted bonds, and Z(D) for the integral with K₀ on the
remaining bonds and one on D. Let H=Δ+μ²I be the graph operator and
Z_A=c^V det(H)^−1/2 the fully active partition. Then

    Z(D) ≤ 2(C μ^−4)^|D| (1+Z_A).

Indeed deletion leaves at most 1+|D| connected components and hence
at most 2^(1+|D|) assignments of arcs. Isolated vertices integrate
at cost at most one. Each frozen vertex of degree less than eight
costs at most a fixed constant. On the nonisolated active set B with
degrees d_i≥1, the densities a(u)^{d_i}du are bounded by
C^{8−d_i} c exp(−μ²(d_i/8)ξ²/2)dξ/√(2π), since J'≥2π and c is
bounded above and below. The Gaussian determinant uses the remaining
graph Laplacian plus diagonal μ² d_i/8. Relative to the principal
compression H_B the difference is supported on at most 2|D| endpoints
of deleted edges. Its rank is at most 2|D| and both spectra are in
[μ²/8,C], giving at most (C/μ²)^|D| loss in the inverse square root
determinant. The weaker power four is convenient. Also

    log det H_B ≥ Tr_B(log H) = (|B|/V) log det H

by scalar Jensen on each eigenvector of the compression and translation
invariance of H. Thus c^|B| times the inverse square root of this
compressed determinant is at most Z_A^{|B|/V}≤1+Z_A. This proves
the deletion comparison.

The perturbation in the full partition is at most
2[(1+C ε μ^−4)^{4V}−1] times the original. This vanishes uniformly
for V≤2N⁴. The unnormalized law increases pointwise, so the normalized
periodic laws agree in total variation up to o(1).
Write T_ε−T₀ on the common slice Haar space using the symmetric
splitting of magnetic factors. Expand its nonnegative kernel over
marked factors, at least one per transition. Each vertical difference
is ≤ε, and each magnetic half difference ≤√ε. When one half is marked,
drop the remaining half at cost sup sqrt(K₀)≤C μ^−1/4. In the cyclic
trace an entire deleted bond is thus charged at most C√ε μ^−5 per
marked slot including the previous deletion comparison. Two marked
halves only improve this estimate. There are 7N³ slots per transition.
For even n large enough,

    Tr((T_ε−T₀)^n) ≤ 2 Z₀(n) [(1+C√ε μ^−5)^{7N³}−1]^n,

where Z₀(n)=Tr T₀^n. At fixed parameters the compact difference is
selfadjoint and the unperturbed top is one. Taking even roots yields
‖T_ε−T₀‖≤(1+C μ^7)^{7N³}−1=O(N^−4)=o(h). Min–max and normalization
preserve a physical threshold at least g/2. The top remains simple
and invariant. Normalization alters trace ratios over O(N) steps by
o(1). No perturbation parameter must be chosen by continuity.

## Two short periods at one coupling

For a shortening to n steps with nh in a fixed positive compact
interval, the active pressure increase per site is at most
log W(nh)/(nV₃), using the top transfer at that transverse shape.
If each transverse length L_i lies in [n,N], then

    log W(nh) ≤ C V₃/n³ + C(1+2gL+log(N/n)).

Indeed nμ=(n/N)exp(−2gL) for the zero oscillator. Excluding it, the
count of centered frequencies with n|k|≤u is bounded by
C Σ_{∅≠S⊂{1,2,3}} u^|S| ∏_{i∈S}(L_i/n)
by the set of nonzero coordinates. Each coefficient is ≤V₃/n³.
Sum against −log(1−exp(−c u)) by dyadic shells at zero and unit
shells at infinity. In the two successive reductions V₃ is N³
and then nN². After division by h⁴ this yields a uniform bound.
For the full unperturbed pressure use max(0,p_A)≤p₀≤max(0,p_A)+log(2)/V.
For the softened pressure use log Z_ε−log Z₀≤C V ε μ^−4 from deletion.
All shapes retain the original c, μ and ε.

This example has no gauge constraints. Its edge weights are not
Wilson plaquettes and the two arcs have no gauge interpretation.
