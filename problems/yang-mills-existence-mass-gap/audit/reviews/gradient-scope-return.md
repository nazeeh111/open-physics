# Independent review of the double-commutator estimate

The Stack+ packet **7dc656d5d7ccbd51840258a83a7fb7a478646192145daee470eb13b2d6affb1f** verified. The gradient.md SHA-256 was **dbd6fe5b873c46c1cceaab54c2bdd63826afdb6d5fb57f1a0eb0b6552b53a645**.

**Decision.** The proposed estimate $\Delta(s,R)\le C sR$ in three spatial dimensions passes on the stated local, cyclic, positive-energy representation. The first section below gives a direct proof with explicit handling of nonsmooth observables and a sharper result on arbitrary narrow momentum regions. The exponent for shrinking joint momentum regions is optimal in the free scalar model. In two spatial dimensions even qualitative convergence may fail. None of these results proves the required stress decay in an interacting Yang–Mills vacuum.

## The commutator and the compression

Let $d$ be the spatial dimension and $P_E$ the energy projection through energy $E$. Fix a self-adjoint local contraction $A$ in a double cone of radius $R$. Smooth in spacetime by a nonnegative mass-one bump supported strictly inside a double cone of radius $r\le R$. Weak integration suffices, since translating the test is norm differentiable in $L^1$ and integration against the bounded orbit has operator norm at most the $L^1$ norm of the test. The resulting $B$ and its derivatives are localized in the double cone of radius $2R$. The first derivatives have norm at most $C/r$.

For real compact smooth $g$ integrate the spatial orbit of $B$ against $g$ to obtain $X$. Norm differentiability of the orbit gives domain preservation for $K=H\pm P_i$, bounded commutator and domain preservation by $\exp(itX)$, for example by differentiating the conjugated exponential in norm. The double commutator has norm at most
\[
  \frac C r\iint |g(x)g(y)|\mathbf1_{\{|x-y|\le4R\}}\,dx\,dy
             \le C_d R^d r^{-1}\|g\|_2^2 .
\]
Locality suffices including the differentiated operator, since the entire smearing support is inside the enlarged double cone. The last step is the convolution inequality. For a unit vector of energy at most $E$, the nonnegative function $\langle\psi,e^{itX}Ke^{-itX}\psi\rangle$ has value at zero at most $2E$. Its second derivative is bounded uniformly on the whole line by the displayed operator norm since conjugation is unitary. The resulting upper Taylor parabola is nonnegative for all real $t$, so the square of the first derivative is at most twice the initial value times the curvature bound. Subtracting the two choices of sign separates the spatial commutator. By integration by parts and the self-adjoint compression norm formula this yields
\[
 \left\| P_E\int \partial_i g(x)\alpha_x(B)\,dx\,P_E\right\|
       \le C_d \sqrt{E R^d/r}\,\|g\|_2 .
\]

One can undo the smoothing without a Fourier multiplier. Write $Y_A=\int\partial_i g(x)\alpha_x(A)\,dx$ and analogously $Y_B$. Translation covariance makes $Y_B$ the spacetime smoothing of $Y_A$ by the same bump. Take $r=c\min(R,E^{-1})$ with small fixed $c$. On the energy band, each translation in this bump differs from identity in norm by at most $C c$ by the forward cone. Since $P_E$ commutes with the translations, the compression of $Y_B-Y_A$ has norm at most $2Cc\|P_E Y_A P_E\|$. Absorb this term. This gives the preceding gradient bound on the original nonsmooth local observable, with coefficient $C_d R^{(d-1)/2}\sqrt{E(1+ER)}$. Complex tests and arbitrary trace-class finite-energy functionals follow by real decomposition and duality. In particular the Fourier transform of the spatial orbit tested against such a functional has squared integral against $|k|^2$ bounded by $C_d E R^{d-1}(1+ER)$ times the squared trace norm, with a possible distribution supported at zero treated as below. In the terminology of Dybalski this gives infrared order at most two for bounded local observables after vacuum subtraction.

## Fourier inversion and the scalar part

For a unit vector in a joint spectral set of energies at most $E$ whose spatial projection has diameter $\kappa$, put $f(x)=\langle\psi,\alpha_x(A)\psi\rangle$. Its spatial Fourier support lies in the difference set, hence in $|k|\le\kappa$. One direct justification is to approximate the restricted spatial generators by step functions with finite joint spectra in a shrinking neighborhood of the spatial set. Their orbits converge uniformly on compact spatial sets in norm on this subspace. The matrix elements are uniformly bounded, so the finite sums of exponentials converge as tempered distributions. This proves the support claim without treating a two-variable operator-valued spectral distribution as a finite measure.

The gradient estimate gives a distributional $L^2$ gradient with the same Fourier support. Away from zero recover the Fourier transform of $f$ by contraction with $-ik/|k|^2$ under the usual convention. For $d>2$ this gives an $L^1$ function with norm at most $C_d\kappa^{(d-2)/2}\|\nabla f\|_2$ by Cauchy–Schwarz. Its inverse Fourier transform is continuous and vanishes at infinity. The remainder is supported in frequency at zero and hence is a polynomial in space, necessarily constant by boundedness. The mean ergodic theorem on spatial balls sends the averaged translate of $A$ applied to $\Omega$ to $\omega(A)\Omega$. The norm of the commutator of that average with a fixed bounded local operator tends to zero by the bounded-volume overlap of translated double cones. Cyclicity and uniform boundedness imply strong convergence on the full space, identifying the constant. The assumption on spatially invariant vectors follows from the joint cone condition, a unique zero-energy vacuum, Lorentz covariance and boost continuity. The boosted copies of $\{\mathbf p=0,\ a\le E\le b\}$ for different velocities are disjoint when $a>0$, so there can be no nonzero vector on such a ray.

Consequently for the joint projection $P$ just described,
\[
        \|P(A-\omega(A))P\|
         \le C_d R^{(d-1)/2}\sqrt{E(1+ER)}\,\kappa^{(d-2)/2}.
\]
If the energy diameter is also at most $\kappa$, subtract one common phase from each compressed translation and use $r=c\min(R,\kappa^{-1})$ in the same absorption argument. This replaces $1+ER$ by $1+\kappa R$. When $\kappa R>1$ and $\kappa\le E$, the trivial norm estimate suffices for the bound with that last factor omitted. The low-energy case has $\kappa\le2E$, so the estimate on the entire energy band is $C_d(ER)^{(d-1)/2}$ using the trivial bound for $ER\ge1$. In the packet dimension this is linear.

A further consequence in $d\ge3$ concerns arbitrary normal states of finite mean energy $E$, with no spectral cutoff. For a unit vector split off the energy tail above $1/R$, of norm at most $\sqrt{ER}$. Pair each dyadic band $2^{-j-1}/R<H\le2^{-j}/R$ with itself and all lower bands combined, counting the off-diagonal pair in both orders. The compression costs $C_d2^{-j(d-1)/2}$ and the band norm is at most $\sqrt{2^{j+1}ER}$. The resulting geometric sum is bounded by $C_d\sqrt{ER}$. The remaining vacuum block vanishes. Convexity and Cauchy–Schwarz give the same result for density matrices. The square-root rate is sharp by a superposition of the vacuum and a fixed nonzero bounded-energy vector with a nonzero local off-diagonal matrix element.

For the detector application the parameters $2s,d_0/s$ have product $2d_0$. Choosing $2Cd_0<1$ contradicts the gapless detection conclusion at all candidate scales under its separate $V(s)=o(s^4)$ hypothesis. This requires the same local algebra and energy generator. If only the stress net is available, a separate full-spectrum result $M\le2m$ can first force a gapless stress space from $m=0$. One can then work on the Poincaré-invariant stress-word subspace provided the detector hypotheses, charge identities and affiliated stress operators are verified there. This avoids identifying the stress algebra as cyclic on the full representation without proof.

## Sharpness and countertests

For the massless scalar in $d\ge3$ use a real, even, smooth time-zero test $f$ supported strictly in the spatial unit ball, of nonzero integral. With the normalization $\phi(f)=a^*(q)+a(q)$, $q(k)=\widehat f(k)/\sqrt{2|k|}$, the bounded self-adjoint $\sin\phi(f)$ is localized in the unit double cone. Time-zero Weyl localization follows also by time-delta approximation with slightly smaller spatial support and strong continuity on the one-particle norm. On the unit vector $(\Omega+\eta_s)/\sqrt2$ with $\eta_s$ the normalized truncation of $q$ to $|k|\le s$, its expectation equals $e^{-\|q\|^2/2}\|\mathbf1_{|k|\le s}q\|$. Indeed the even particle-number changes cancel in the sine. The expression has order $s^{(d-1)/2}$. Dilation of the test gives the corresponding dependence on $sR$.

The sharper patch exponent is also attained. Fix $E>0$, $R=1$, take $n=\lfloor E/\kappa\rfloor$ and use $g_\kappa$ the $L^2$-normalized indicator of the momentum ball of radius $\kappa/2$. In the $n$-particle sector take the symmetric wave function
\[
    \psi_n(k_1,\ldots,k_n)=Z_n^{-1/2}
       \prod_i g_\kappa(k_i)\mathbf1_{\{|\sum_i k_i|\le\kappa\}},
\]
and similarly $\psi_{n-1}$. Each has energy at most $E$ and total momentum of magnitude at most $\kappa$. Here $Z_j$ is the probability that the sum of $j$ independent uniform draws in that ball has size at most $\kappa$. Their sum density is radial nonincreasing by convolution, as follows by layer cake and the decreasing intersection volume of two balls under separation. Thus $Z_n\le Z_{n-1}$ and the probability that the shorter sum has size at most $\kappa/2$ is at least $2^{-d}Z_{n-1}$. For small $\kappa$ choose the sign of $f$ so $q>0$ there. Keeping this smaller event gives
\[
 \langle\psi_n,a^*(q)\psi_{n-1}\rangle
       \ge 2^{-d}\sqrt n\int q\,g_\kappa
       \ge c\sqrt E\,\kappa^{(d-2)/2}.
\]
Separate the high-momentum modes, in the vacuum on both states. They supply the positive factor $e^{-\|q_{\rm high}\|^2/2}$ to the sine matrix element. On the remaining modes the difference between sine and its linear part costs at most $C n^{3/2}\|q_{\rm low}\|^3$ by the scalar third-order remainder and the creation and annihilation bounds. It is of smaller order for fixed $E$ and $d>2$. To require a narrow energy band too, divide both states into energy bins of width $\kappa$. The low linear field connects only equal or neighboring bins, as its single active quantum has energy at most $\kappa/2$. The sum of products of the two bin norms over these pairs is at most three by Cauchy–Schwarz. Some pair of normalized pieces therefore has a linear matrix element at least one third the displayed lower bound. Their union has joint energy-momentum diameter $O(\kappa)$ and the same cubic error bound persists. This also gives a lower test for any proposed universal infrared order below two, by the same Fourier inversion with the putative smaller exponent.

The condition $d>2$ in the inversion has a substantive endpoint. For the massless scalar in two spatial dimensions, take the normalized coherent vector with real displacement
\[
       u_\epsilon(k)=
           c\,\mathbf1_{\{\epsilon\le |k|\le1\}}
                       |k|^{-3/2}/\log(1/\epsilon).
\]
This is square integrable for each $\epsilon>0$. Its mean energy is $O(1/\log(1/\epsilon))$ by the radial integral. Its Weyl phase $2\operatorname{Re}\langle q,u_\epsilon\rangle$ tends to a tunable nonzero value proportional to $c\,\widehat f(0)$, so the expectation of the bounded sine stays away from zero for suitable $c$. Take $\epsilon=\exp(-s^{-2})$ and project onto energies at most $s$. The discarded norm is $O(\sqrt s)$ by the energy estimate, hence the normalized projected vectors retain that nonvanishing local expectation. This example is consistent with the known change in the energy-connected vacuum structure in two spatial dimensions.

## Prior art

* [Dybalski, A sharpened nuclearity condition and the uniqueness of the vacuum in QFT](https://arxiv.org/pdf/0706.4049#page=7), Proposition 2.5, gives qualitative uniform local convergence for states concentrated in shrinking energy-momentum balls under the sharpened nuclearity condition. It is a particularly close comparison.
* [Dybalski, Spectral Theory of Automorphism Groups and Particle Structures in Quantum Field Theory](https://arxiv.org/pdf/0901.3127#page=24), equations (2.2.15) and (2.2.22), records the general Buchholz upper bound $d+1$ for infrared order. Theorem 2.2.5 and Appendix C give order two among the massless scalar examples in spatial dimension at least three. [Dybalski's earlier account](https://arxiv.org/pdf/0803.1468#page=11), equations (47)–(51), discusses the shifted vacua in dimension two and the sharp free massless weight.
* [Herdegen, On energy-momentum transfer of quantum fields](https://arxiv.org/pdf/1405.5317#page=13), Proposition 8, concerns an operator with a one-sided energy weight and uses order $k>2$ for a spatial $L^2$ estimate in dimension three under fast commutator decay. The present argument is for two-sided bounded energies.
* [Longo, A Bekenstein-type bound in QFT](https://arxiv.org/pdf/2409.14408#page=11), Theorem 3.2, assumes the state is localized in the sense of agreeing with the vacuum on the causal complement, and bounds a relative entropy. That stronger quantity and the exterior assumption differ from the norm bound above.

I did not find a universal two-sided order-two result or a counterexample in spatial dimension at least three in the literature checked. This is a comparison of verified statements, not a claim to exhaust the literature. The following independent finite controls test the scalar discriminant, radial factors and a discrete version of centered-sum concentration.

```python
"""Independent algebraic controls for the spatial gradient estimate."""
from fractions import Fraction as F
from itertools import product


def profile(d):
    # Dimensionless radial integral for |k|^-2 at cutoff 2.
    assert d>2
    return F(2**(d-2),d-2)


def concentration(n):
    # Tuples of i.i.d. integers chosen uniformly from {-1,0,1}.
    # This is an exact discrete control of the centered-sum argument,
    # not itself the continuum example.
    mass={0:1}
    for step in range(1,n+1):
        old=mass
        mass={i:sum(old.get(i+j,0) for j in (-1,0,1))
              for i in range(-step,step+1)}
        assert all(mass[j]>=mass[j+1] for j in range(step))
        z=sum(mass.get(i,0) for i in range(-2,3))
        prev=sum(old.get(i,0) for i in range(-2,3))
        assert z<=3*prev
        for k in (-1,0,1):
            both=sum(old.get(i,0) for i in range(-2,3) if abs(i+k)<=2)
            assert both*2>=prev
        assert sum(mass.values())==3**step


def discriminant():
    # q(t)=a+b t+c t²/2 serves as the Taylor upper bound.
    count=0
    for a,b,c in product(range(8),range(-12,13),range(1,12)):
        t=F(-b,c)
        assert (a+b*t+c*t*t/2>=0)==(b*b<=2*a*c)
        count+=1
    return count


if __name__=="__main__":
    assert [profile(d) for d in (3,4,5)]==[F(2),F(2),F(8,3)]
    print(discriminant(), "discriminant checks and 3 radial shell controls passed")
    concentration(100)
    print("100 finite centered-sum bounds passed")

```
