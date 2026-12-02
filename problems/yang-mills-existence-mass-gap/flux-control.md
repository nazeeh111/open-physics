# A physical electric-flux gap with exponentially slow local heat bath

Consider two-dimensional pure $U(1)$ heat-kernel gauge theory on a periodic lattice of spatial circumference $R$ and Euclidean time length $T$. Fix $R,T,g>0$ and take commensurate spacings $a$ with $n_x=R/a$, $n_t=T/a$ integers at least three. Let $V=n_x n_t$, $t=g^2a^2$, $v=Vt=g^2RT$. Write $\phi_t(x)=(2\pi t)^{-1/2}e^{-x^2/(2t)}$ and $k_t(\theta)=\sum_{j\in\mathbb Z}\phi_t(\theta+2\pi j)$ for the circle heat kernel relative to Lebesgue measure on $(-\pi,\pi]$. Each elementary plaquette carries this weight. Multiplying by $2\pi$ gives the density relative to normalized Haar with the same normalized Wilson ensemble.

The normalized physical transfer through one time step has first excitation energy $g^2R/2$ at every cutoff. Meanwhile the spectral gap per forward-and-reverse pair of local link heat-bath sweeps is $O(Ve^{-\pi^2/(8g^2a^2)})$ as $a\to0$. The constants below depend on fixed $g,R,T$. This comparison distinguishes two operators and does not address the four-dimensional non-Abelian problem. The electric-flux spectrum and the topological freezing of local simulations in two-dimensional lattice theories have been studied previously. [Korcyl, Koren and Wosiek](https://arxiv.org/abs/1210.6632), [Topological sectors of two-dimensional lattice gauge theories](https://arxiv.org/abs/2411.11593)

## Plaquette law and integer flux

Orient all plaquettes consistently. Their group elements have product one because each link cancels against its inverse. In the Abelian case the map from link phases to plaquette phases is a continuous group homomorphism onto this product-one subtorus. For surjectivity, select a dual spanning tree. Set links not crossed by that tree to one, then peel dual leaves, setting the single remaining link at each leaf to match its prescribed face transport. The root face is automatic by the constraint. Haar on the links thus pushes forward to Haar on the subtorus. Multiplication by the plaquette weights gives the law of independent circle heat kernels conditioned on their circle sum being zero, with the conditioning taken by continuous-density disintegration. The remaining link degrees of freedom do not change the marginal argument.

To lift the law, start with independent real $N(0,t)$ variables $X_p$ and condition $\sum_p X_p=0\bmod 2\pi$. The integer $K$ selecting the hyperplane $\sum X_p=2\pi K$ has the exact mass function
$$
 w_j=\frac{e^{-2\pi^2j^2/v}}{\sum_{h\in\mathbb Z}e^{-2\pi^2h^2/v}}.
$$
Given that hyperplane, the vector has its ordinary Gaussian bridge law. This follows by disintegrating the real sum, whose density is $\phi_v$. The principal angles $\theta_p=\operatorname{Arg}(e^{iX_p})$ then have the plaquette law above. Define $Q=(2\pi)^{-1}\sum_p\theta_p\in\mathbb Z$. It agrees with $K$ whenever all $|X_p|<\pi$.

A single lifted coordinate has density $\phi_t(x)k_{v-t}(-x)/k_v(0)$. Indeed the other Gaussians have wrapped sum with density $k_{v-t}$. The Fourier series $2\pi k_s(\theta)=\sum_{n\in\mathbb Z}e^{-sn^2/2}e^{in\theta}$ follows by periodizing the Gaussian. Since $v-t\ge v/2$, the ratio is at most $M_v=1+2/(e^{v/4}-1)$ using $n^2\ge n$ and $2\pi k_v(0)\ge1$. Thus
$$
 \Pr(|\theta_p|\ge u)\le\Pr(|X_p|\ge u)\le2M_v e^{-u^2/(2t)} \quad(0<u\le\pi).
$$
A union bound gives $d_{\rm TV}(\mathcal L(Q),w)\le\Pr(Q\ne K)\le2VM_v e^{-\pi^2/(2t)}$. In particular $\operatorname{Var}(1_{\{Q=0\}})\to w_0(1-w_0)>0$ at the fixed physical area.

## A sweep bound for the sampler

One link heat bath draws that link from its conditional law given all other links. Exactly two oriented plaquette angles change, in opposite directions modulo $2\pi$. Their sum modulo $2\pi$ is conserved. If both old and both new principal angles have absolute value less than $\pi/2$, both pair sums lie in $(-\pi,\pi)$ and must coincide as real numbers. Thus $Q$ cannot change. At equilibrium a single update leaves the full law stationary. Applying the marginal bound to the four old and new angles gives $\Pr(Q'\ne Q)\le 8M_v e^{-\pi^2/(8t)}$.

Let $K$ be one sweep through a fixed order of all $2V$ links. Each heat bath is a self-adjoint conditional expectation, so the adjoint sweep reverses the order. Use the positive self-adjoint sampler $P=K^*K$, one forward-and-reverse pair, whose $4V$ individual updates each preserve stationarity. A union bound gives pair-of-sweeps change probability at most $32VM_v e^{-\pi^2/(8t)}$. For the relaxation gap $\inf_{\operatorname{Var}F>0}\langle F,(I-P)F\rangle/\operatorname{Var}F$ take $F=1_{\{Q=0\}}$. Its Dirichlet form equals $\frac12\mathbb E[(F'-F)^2]\le\frac12\Pr(Q'\ne Q)$. Therefore
$$
 \operatorname{gap}(P)\le\frac{16VM_v}{\operatorname{Var}(1_{\{Q=0\}})}e^{-\pi^2/(8g^2a^2)} .
$$
This is an upper bound on the relaxation rate, with no matching lower bound asserted. It concerns the forward-and-reverse local Monte Carlo sweeps of whole space-time configurations.

## Physical circle transfer

On a spatial circle the gauge-invariant slice data reduce to the holonomy $e^{i\varphi}$, by fixing all but one link along the circle. A one-step time strip between two such circles has $n_x$ face holonomies with prescribed sum $\varphi'-\varphi\bmod2\pi$. Integrating the free links yields the convolution of $n_x$ circle heat kernels. This follows by fixing all but the one product constraint, successively integrating a link between adjacent plaquettes on the strip. The normalized physical transfer is convolution by $k_{n_xt}$ and sends $e^{in\varphi}$ to $e^{-n^2 n_x t/2}e^{in\varphi}$. Comparing with $e^{-aH}$ gives $E_n=g^2R n^2/2$. The first positive excitation at fixed circumference has energy $g^2R/2$. Taking the Euclidean time direction periodic computes the thermal trace of the same transfer operator. The integer $n$ here labels electric-flux eigenstates. The variable $Q$ used by the sampler test depends on the entire periodic history.

## Analytic check

Run `python3 flux_control_check.py`. It checks the wrapped Gaussian by independent image and Fourier sums, uses a geometric tail bound for the discrete-flux normalization, and evaluates the explicit flux-error and sweep-gap bounds along a sequence with $g^2=4\pi^2$, $R=T=1$. The program reports the proven analytic envelopes evaluated in ordinary floating point. They certify a mechanism for slow local sampling in a compact Abelian control model with a known physical transfer spectrum.
