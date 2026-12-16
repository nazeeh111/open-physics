# Integrated spin-two and smooth-profile tests

I checked Theorems 1.1 and 1.2, the all-scales corollary and the smooth-profile corollary in work/gradient14/curl-weight.tex. Stack+ verified workspace-root packet 663477d4b470d2b4c910c591a2b26f0d79ec98302a3202a9e8e84105d04a512c at SHA-256 e162e18fb518c5feecfbd5b48f4bed90cd8e6026dcbc261c94719d957ef1b8ae.

**Decision.** The arguments pass with the intended symmetric stress tensor. Please state index symmetry $T_{\mu\nu}=T_{\nu\mu}$ explicitly in Section 2, item 1. That item currently says conserved Hermitian Lorentz tensor. Hermiticity as a field does not specify symmetry between the two indices. An arbitrary nonsymmetric spatial rest polarization can have an antisymmetric part contributing to the curl. This is an input to the spin-two identification, though unnecessary for some of the operator estimates. I found no further obstruction in the stated domain, cutoff or integration hypotheses. The estimates still need a separate Yang–Mills upper bound to yield strict exclusion.

## From charges to the low-energy projection

Integrating the two derivatives against $-|x|^2\chi/2$ gives the angular density and a term with $\nabla\chi$ on its distant annulus. That term commutes with the compactly supported word by spacelike separation. For the radial mollifier the orbital action vanishes and the two-form index rotates as stated. Intermediate energies can first be inserted as orthogonal projections in the inner product of the two smeared vectors on the exterior word domain. The proof never requires a sharp spectral projection to preserve the word domain. The spatial and time integrals are compact for each commutator estimate. Norm continuity under translations on the bounded exterior bands gives norm convergence of the output mollifier there.

The time average has derivative cost $2^n(n!)^2$ and the inverse between separated energy blocks costs the reciprocal gap by the norm-convergent exponential integral. Integer rounding in the time estimate gives $4^{-n}\le4\exp(-(\log4)\sqrt{Rg/8})$. For $g=a(2^{-l-1}+j)$ and $R=2^{14}4^l/a$ the damping exponent is at least $36\cdot2^{l/2}\sqrt{j+1}$. The induction works because $2^{77}\cdot1025\cdot 2^{-93}<32\cdot2^{-10}$. No infrared regularity is used at this step.


The noncompact time test in spectral exclusion is justified against bounded-energy word vectors. Approximate its spatially compact Schwartz smearing by tests compact also in time, using temperedness on the word domain and convergence of the integrals of bounded point blocks. Step partitions then give zero for each output band at or above $a$ by the transfer support. The compression below $a$ already vanishes. Testing the vector against dense bounded-energy words therefore gives annihilation. For the angular commutator the omitted temporal tail converges in every Schwartz seminorm even after multiplying by $|x|^2\chi_L(x)$, since its time starts at $L/4$ and only polynomial costs in $L$ occur. Tempered joint vacuum distributions give convergence in the word-vector norm. The projected rotation derivative vanishes. The three half-turns and translation covariance force zero spatial momentum, and a fixed small boost on any compact subinterval of $(0,a)$ rules out all positive spectral weight there. This reasoning works for continuous spectral accumulation.

## Operator and vacuum comparison

The local projection in Section 4 preserves the domain of the closed smeared field by spectral calculus of its absolute value. Symmetry suffices for moving the field onto the bounded-energy test vector. The test probability $p_N$ follows by the compressed lower bound and the complementary threshold. The analytic time average on $[-r,r]$ uses the negative logarithm sign in the correct direction. At $ih$ its Poisson density there is at least $1/(2\pi h)$. Jensen gives the exponent $-2h$. Projecting the output to $[0,2s)$ yields failure norm at most one half. The competing local bound is $208r<1/4$. Here cyclicity refers to the full representation.

In the truncated comparison all output bands above $B$ including a straddling band are estimated by the initial smooth test. They cost $O_{B,k}(s^{k-1})=o(s^5)$ for $k>6$ also larger than $p+1$. For the selected near maximizer, $M(s)\ge c s^6/a$ and boundedness on $(0,B]$ force $s\to0$. Thus the finite-$B$ envelope is valid at $N=6$ regardless of the high-energy degree. For variable $N$ in the all-scales corollary use the untruncated estimate instead. The loss $\exp(O((N\log N)^2))$ and the cutoff shift $20\ell/N$ both cost at most $\exp(O((\ell\log\ell)^{2/3}))$ in the resulting ratio. The tail $x\ge s/a$ is bounded with a theory-dependent coefficient but exponent $-20\ell$. The last inequality on mixed momentum densities uses derivatives on the vacuum, costing at most $s$ for each of the two terms.


## Covariant spectral measure and the logarithmic moment

For a symmetric tensor a null rotation acts unipotently on the finite range of the covariant polarization matrix, and positivity makes the action unitarizable there. It is trivial. The null fixed space is generated by $pp$ and the metric, with only $pp$ conserved. The spatial curl annihilates it and the scalar timelike channel. In the timelike frame with momentum along axis three the two surviving traceless projector entries each have weight $1/2$. The curl contributes $|p|^4/\sigma$ summed over components. The shell measure is $|p|\,dE/(4\pi^2)$, giving exactly the displayed energy density. The inverse-square bound follows from the positive time-time polarization on the bounded nonzero momentum annulus. Local finiteness there follows from positive temperedness. No density in invariant mass is required.

After Tonelli the weight is $W(z)=z^2\int_{\sqrt z}^\infty (x^2-z)^{5/2}(1+x)^{-12}\,dx$. The stated bounds suffice. For a sharper version,
\[
 W(z)\le\min\{z^2/2772,8/(693z)\},\qquad
 \int_0^\infty W(z)\frac{dz}{z}
      =\mathrm B(2,7/2)\mathrm B(10,2)=2/3465 .
\]
For the first estimate use $\mathrm B(6,6)$ and then scale $x=\sqrt z\,y$ with $\tfrac12\mathrm B(3,7/2)$. For the second interchange $z,x$ and set $z=x^2v$. The below-$u$ correction is essential. Taking $v=B\sqrt u$ already suffices because $u/v^2$ is constant, and the error vanishes after division by the logarithm. Thus the sharper kernel yields $3465\pi^2\gamma$ in the logarithmic moment and $(693/2)\pi^2\gamma$ in the window.

## Smooth separated profiles

The sign of the Euclidean mixed components cancels under reflection. Spatial smearing gives the squared Fourier modulus, and temporal reflection gives a square of the same Laplace transform. With $tE\le1$ the three factors are bounded below jointly by $e^{-5/4}\cos^2(1/8)>1/10$. For $a,E\le B\le1/(4t_0)$ the interval $[1/(2(a+E)),1/(a+E)]$ begins at or after $t_0$. The time integral therefore yields $e^{-1}(1-2^{-12})/120$ times the required weight. The upper bound $G(t)\le F(3t/4)$ is valid even for non-even profiles and controls the large-time tail without any ultraviolet assumption beyond the heat norm at a positive time.


For either logarithmic time estimate, the cutoff $a_R=12\log(R/t_0)/R$ gives an optional improvement. The omitted tail is bounded by a fixed multiple of $\int_R^\infty t^9(1+a_Rt)e^{-a_Rt}dt=O(R^{10}e^{-a_RR})$, vanishing at this cutoff. Then $\log(a_0/a_R)/\log(R/t_0)\to1$ and the factor $1/2$ can be omitted.

## Independent controls

Run python3 -B work/dynamics-resume/curl_combined_audit.py, SHA-256 934fdc71ed54a3eaa43b88e29fcda16af2f2481f1fdbfc13fec602394603a90d. The 372 exact projector tests include a skew rest polarization which would contribute as much as the symmetric traceless one in the absence of symmetry. There are 2,500 intermediate-band checks, exact beta integral constants, below-endpoint examples with finite inverse-square measure but divergent uncorrected tails, and a check of the accelerated Abel cutoff.
