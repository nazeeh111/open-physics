# Spectral powers, shifts and radial traces

I verified Stack+ packet 8dafe392ebe52b4ec8a3faea3250406969b746d9f03571464153d9790a4320db under work/dynamics-resume, cone-powers.md SHA-256 5938ce1d9bcc7723bbef47e9d10d720bfea66cd56733d1de8cc55880b398e52e. The plan and the subsequent simplification using the prefactor $q^{-3}$ both pass. In the simplified version use the holomorphic ratio $Z q_0^3 e^{-Vf}$ when fixing the logarithm.

## Cone integral

Writing $\beta$ for the transform exponent, radial integration at $t=1,x=0$ gives the normalization
\[
 C_\beta^{-1}
       = \pi^{3/2}\Gamma(\beta-1)\Gamma(2\beta)/
                       \Gamma(\beta+1/2).
\]
Indeed the spatial ball integral before multiplying by $e^{-E}$ is $\pi^{3/2}E^{2\beta-1}\Gamma(\beta-1)/\Gamma(\beta+1/2)$. The boost of unit determinant and the positive dilation give the identity for imaginary shifts in the real timelike cone. On the complex tube $\Re z>|\Im w|$ the quadratic form $q=z^2+w\cdot w$ cannot lie on the negative ray. When its imaginary part vanishes one has $|\Im z|\le|\Re w|\,|\Im w|/\Re z\le|\Re w|$ and hence $\Re q>0$. Holomorphy follows by exponential domination on compact subsets. The real timelike set is open in a maximal real subspace, so uniqueness extends the identity to the whole tube.

For the simplified density $q^{-3}\exp(Vf)$ the term of order $n$ has $\beta=nd+3$ and $\beta-2=nd+1>n$ for every $d\ge1$, including $n=0$. The derivative of order $n$ of $(E-R)^{\beta-2}(E+R)^{\beta-2}$ is a sum of nonnegative terms on $E>R$. It vanishes continuously at $R$ and all integrations by parts have zero boundary term. At $R=0$ the homogeneous degree $2(\beta-2)-n>0$ gives the same conclusion at the vertex. No singular boundary measure has been assumed.

## Poisson summation and rounding

At fixed real time every power and its spatial transform are integrable. The inverse coefficient density at fixed momentum is continuous after the energy integration by dominated convergence locally. Fourier inversion on a fundamental spatial cube gives the weight $(2\pi/P)^3$ for that momentum. Nonnegativity of the coefficients and Fejér convergence at the origin imply absolute summability there. After summing the powers, use the weight at real time $\Re z-|\Im w|$ to obtain absolute convergence and normality on compact tubes. In the simplified expression all nonzero spatial translates have a common summable majorant of size $C_K(P|k|)^{-6}\exp(C_K V P^{-1-\alpha})$ at large $P$ on each fixed compact set.

The floor of a cumulative energy function is a positive integer counting function. Integration by parts gives a momentum-wise error at most $|z|e^{-\Re z|p|}/\Re z$, with factor one in the real case. The total cost is $O_K(V)$ on compact tubes by the grid count. The nominal $p=0$ error is covered by the added vacuum; the other errors at real shifts are bounded by the added zero-momentum levels at energies $|p|$. Hence at every real time and shift the trace is positive. The prescribed-gap modification preserves positivity by the stated bounds below and above the crossover, and changes compact estimates only by $\exp(o(V))$. At $t=P$ the prefactor $q^{-3}$ contributes $P^{-6}(1+|k|^2)^{-3}$ in each term, so the unmodified logarithm is $o(V)$; the same follows after adding $\exp(o(V))$ states. The first positive level can thus be prescribed independently of the limiting pressure.

On compact subsets with $\Re f>0$ the corrected ratio $Z q_0^3 e^{-Vf}$ tends to one exponentially. A consistent local logarithm is $V f-3\operatorname{Log}q_0$ plus the logarithm of that ratio near one. Its derivatives after division by $V$ converge by local uniform holomorphic convergence. The single-power derivative sign $(1+\alpha)(\alpha-3)$ and the velocity derivative sign $|v|-\alpha t$ are correct. The latter excludes $\alpha<1$ for the stipulated convergence on imaginary shifts with cone support. This does not give a threshold for the data restricted to real shifts alone.

## Controls

Run python3 -IB work/infrared-resume/cone_integral_check.py, SHA-256 24d4d625d15146991bd49cb3fb41cbd3cd81e7f05f68f3396167aadec47984dd. The script checks 288 exact Taylor coefficients by integrating the Lorentz-cone polynomials and their derivatives, 216 floor-mass comparisons and 7,821 exact signs. It includes the zeroth power and the exponent-one endpoint.


## Boosted monotonicity and the shell representation

I verified linked Stack+ packet 06b374cf7c6758033aea0fd95cda3e4ea2de8d5e4c5100d0fb087b0e1c01849d in work/dynamics-resume at cone-powers-v2.md SHA-256 4cf431101cc8d70911ae6e9a565b7ba8903710f6f24dc6c46d8a8e5bd0c7b259. The new arguments pass. For arbitrary lengths $L_j\ge P$, the reciprocal lattice tail at $t=P$ is bounded by a multiple of $\prod_j(1+L_j/P)\le8V/P^3$ by exponential decay in the sum of the absolute components after norm comparison. The periodized translates are bounded by the same inverse powers in $|k|$ as for a cube. The quotient of the logarithm by $V$ still tends to zero at $P$.

At fixed $t-|v|=c$ one has $t=(r^2+c^2)/(2c)$. Thus monotonicity of the boosted logarithm gives precisely monotonicity of $(r+c^2/r)\Phi(r)$ by multiplication by $2c$. One lets $c$ tend to zero only after comparing two fixed radii. This requires no uniformity in boosts approaching the cone.

When the logarithm itself has a positive joint transform on the cone, the derivatives at $(t,0)$ are justified by a smaller positive time. The stated $C(t)$ equals the transform weighted by $E^2-|p|^2$, and $[t^3(\Phi-t\Phi')]'=-t^4 C$. This proves cubic decay and finiteness of the integral defining the Laplace transform of $\sigma/E$, with no zero-energy atom. For its boost invariance one can continue along $w=z e$ for each real unit vector $e$ in the open strip $|\Im z|<t$; the principal square root of $t^2+z^2$ has positive real part there. Equality of the resulting Laplace transforms throughout the timelike cone determines the measure by analytic continuation in the tube and ordinary Fourier uniqueness after weighting by a positive time.

The infinitesimal boost generator $p_j\partial_E+E\partial_{p_j}$ annihilates $E^2-|p|^2$. Testing on smooth functions of this invariant times compact momentum functions gives the stated momentum derivative identity after multiplication by $E$. For a nonnegative compact smooth function of the invariant, the weighted momentum measure has zero distributional derivatives and is hence constant times Lebesgue measure. Integrating against any one nonnegative compact momentum function of integral one defines the positive measure $\omega$ of the invariant and gives the product decomposition by tensor tests. The converse uses the invariant shell measure $d^3p/E$, locally finite also at the massless vertex. Finally, after scaling the spatial momentum by $t$, the dominating integrand $e^{-\sqrt{t_0^2 u+|p|^2}}$ is integrable by the trace at $t_0>0$. The surviving integral on $u=0$ is $8\pi$, as stated. This entire shell conclusion is contingent on positivity of the logarithm as a joint transform.
