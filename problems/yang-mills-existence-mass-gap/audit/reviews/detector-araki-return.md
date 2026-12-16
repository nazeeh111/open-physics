# Independent review of the detector entropy estimate

The Stack+ packet **49b838fab5be11dcdc67e1a593b8695e30de221fe09b6141a1771fc3ce02adce** verified. The detector.tex SHA-256 at review was **a40f3a71e647aaf28efab2f1b3b395b526677dbca072fb007d5bc8c5625e6110**.

**Decision.** Theorem 1.3 and Sections 7–8 pass under the stated net and positive-energy assumptions. The estimate applies without requiring the states to coincide with the vacuum on the causal complement. The third energy moment appears in the large-deviation bound. I find no inference here to compactness, nuclearity or the missing Wilson stress suppression.

## Gradient and rare effects

For an effect in the radius-$D$ cone the smoothed first derivatives are local in the enlarged cone and cost $O(1/D)$. Testing the double commutator gives $C D^2\|u\|_2^2$ from the volume of a three-dimensional radius-$4D$ ball times that derivative cost. The Taylor upper parabola of the conjugated nonnegative operator expectation has a nonpositive discriminant. The two signs yield the stated $L^2$ gradient. The mean-ergodic convergence to the vacuum scalar uses the spectrum condition and boosts to eliminate positive-energy spatially invariant vectors, and locality with cyclicity to extend convergence on the vacuum to strong convergence. The derivative in $T$ of the spatially averaged scalar costs $T^{-3/2}\||x|g\|_2\|\nabla F\|_2$. Integration gives the claimed $T^{-1/2}$ dependence.

For $r=1+sR$ and $h=c\sqrt{rL}$, the enlarged amplification estimate uses $r/16\le h/4$. This is the actual size restriction in the harmonic measure bound. At $L\ge C r^3$ increasing $C$ gives $h\ge4r$ and $h\ge c\sqrt C\,r^2$. The probability threshold $p>8e^{-h}$ places the norm of the omitted vector below $1/4$, so every translate in the allowed range has probability at least $15/16$ on the same vector. The spatial and spacetime averaging translations stay in range because $D+T=(2r+h/2)/s\le h/s$. The average discrepancy is therefore at least $15/16-1/4$. By the gradient estimate its upper bound is $O(r/\sqrt h)$, which can be made strictly smaller by increasing $C$. This yields the rare-effect bound without a volume-dependent constant.

## Exact entropy formula and energy moments

[Correa da Silva, Fröb, Lechner and Sangaletti, equations (1.4) and (1.5)](https://arxiv.org/pdf/2607.05195v1#page=5) use the positive-part normal functional norm and weights $1/t$ and $1/t^2$, with a difference of total masses which vanishes for states. Their [Theorem 3.19](https://arxiv.org/pdf/2607.05195v1#page=37) identifies this divergence with Araki relative entropy for all positive normal functionals on a general von Neumann algebra. The change $t=e^u$ leaves precisely the weight one on the forward positive part and $e^{-u}$ on the reversed one. The latter integrates to at most one. The former can only be positive for an effect with vacuum probability $\le e^{-u}$. This avoids any need for a common maximizing test or a choice of measurable maximizers.

Splitting the vector into the two spectral subspaces before applying the square root of the effect gives the factor two on both terms, and density matrix decomposition preserves the estimate. With $s=\delta u^{1/3}/R$ the threshold $u\ge C(1+sR)^3$ holds for $u$ sufficiently large if $\delta$ is fixed sufficiently small. The detector contribution has exponent at least a constant times $u^{2/3}$ and is integrable. The spectral tail integrates to $\delta^{-3}\varphi((RH)^3)$ by Tonelli, with endpoints of the integration interval immaterial.

The finite product copies preserve the spectrum cone and zero-energy line by additivity and nonnegativity of the individual energies. Uniqueness of the vacuum line and absence of nontrivial continuous characters of the proper orthochronous Lorentz group let the vacuum be taken invariant. Cyclicity in the finite product follows by tensoring a dense set, and the universal rough bound is dimension-independent in this Hilbert-space multiplicity. [Longo, Axioms for relative entropy, page 14](https://arxiv.org/pdf/2611.21549#page=14) recalls tensor additivity for normal states via the relative modular operators. The rough bound already gives finiteness here. The third moment divided by $n$ is
\[
 x_3+3(n-1)x_2x_1+(n-1)(n-2)x_1^3.
\]
For $0<x_1<1$ taking $n=\lceil x_1^{-1}\rceil$ gives $1/n\le x_1$, $(n-1)x_1\le1$ and the final term at most $x_1$. Use $2x_2\le x_1+x_3$, a consequence of $t(t-1)^2\ge0$. The other two cases in the paper avoid division by a zero moment or unnecessary products.

## Modular tail, messages and infinitely many species

[Pautrat and Wang, equation (1)](https://arxiv.org/pdf/2010.02177v3#page=2) and [Theorem 1](https://arxiv.org/pdf/2010.02177v3#page=8) use $\alpha(T)=\rho(T)$ and $\beta(T)=\sigma(1-T)$. With $\rho$ the vacuum and $\sigma=\varphi$ the stated orientation gives the lower-tail spectral mass under $\Omega_\varphi$. The theorem is invoked with faithful local states in the manuscript. No faithfulness condition is transferred to the main entropy inequality. For the decoding test, a uniform independent label and the vacuum outcome distribution give success probability precisely $1/N$. Applying the binary relative-entropy bound to this event gives the asserted mean-success inequality.

For the incomplete product of countably many copies, the projections onto the first $n$ factors tensored with the reference vacuum on the rest reduce the diagonal translation representation. They increase strongly to identity. This proves both the cone condition and absence of additional zero-energy vectors by projection to each finite product. The local von Neumann algebras generated by the finite products are isotonic and spacelike commuting, and their global vacuum vectors are dense. A centered local contraction with a nonzero vacuum vector exists because otherwise the globally cyclic orbit would be one-dimensional. Some finite positive energy cutoff retains a nonzero part of that vector. Putting the same observable into the successive factors gives mutually orthogonal outputs of equal nonzero norm for both maps in the paper. Compactness therefore fails even though the state entropy estimate still holds. No entropy additivity over infinitely many state copies is used.

The final gap inference needs the supplementary stress and detector assumptions and the same Hilbert-space identification. In that setting the binary measurement bound with small fixed $d$ does contradict the near-unit window prediction in a gapless representation. The spectral projection exhaustion supplies finiteness under the independent nontriviality assumption.

The script below evaluates twelve noncommuting or degenerate two-by-two density pairs, including pure first states, via numerical midpoint integration. All were within $10^{-6}$ of direct relative entropy and all detected the reversed weights. Eighteen independent product moment computations passed in rational arithmetic.

```python
"""Independent noncommuting two-dimensional and tensor-moment controls."""
from fractions import Fraction as F
from itertools import product
from math import log, sqrt


def dot(r,s):
    return sum(x*y for x,y in zip(r,s))


def entropy(r,s):
    # Bloch vectors r,s encode density matrices (I+r·σ)/2.
    a = sqrt(dot(r,r))
    b = sqrt(dot(s,s))
    assert a<=1 and 0<b<1
    probs = ((1+a)/2,(1-a)/2)
    projection = dot(r,s)/b
    return sum(x*log(x) for x in probs if x>0) - (
        (1+projection)*log((1+b)/2)+(1-projection)*log((1-b)/2))/2


def integral(r,s,n=8192):
    a,b,c = dot(r,r),dot(s,s),dot(r,s)
    # Midpoint integration in x=exp(-u). For t=1/x>=1 at most
    # one eigenvalue of rho - t sigma can be positive.
    val = 0
    wrong = 0
    for j in range(n):
        x = (j+0.5)/n
        f = max(0,(x-1+sqrt(max(0,x*x*a-2*x*c+b)))/(2*x))
        g = max(0,(x-1+sqrt(max(0,x*x*b-2*x*c+a)))/(2*x))
        val += f/x + g
        wrong += f + g/x
    return val/n,wrong/n


def moments():
    tests=0
    for n in range(1,7):
        for u,w in [(F(1,7),F(1,2)),(F(7,5),F(2,7)),(F(3),F(1,4))]:
            x1,x2,x3=(w*u**i for i in range(1,4))
            direct=sum((sum(y)*u)**3*w**sum(y)*(1-w)**(n-sum(y))
                       for y in product((0,1),repeat=n))
            assert direct/n == x3+3*(n-1)*x2*x1+(n-1)*(n-2)*x1**3
            assert 2*x2<=x1+x3
            tests+=1
    return tests


if __name__=="__main__":
    distinct = 0
    for r in ((1,0,0),(.1,.3,.1),(.4,.2,.4),(0,0,0)):
        for s in ((0,0,.5),(-.4,.3,.1),(.3,0,.4)):
            val,wrong = integral(r,s)
            assert abs(val-entropy(r,s)) < 1e-6
            distinct += abs(val-wrong)>1e-4
    assert distinct>=8
    print("12 Bloch integrals passed;",distinct,"detected the reversed weights")
    print(moments(),"exact independent tensor-moment tests passed")

```
