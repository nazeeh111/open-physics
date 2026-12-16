# Independent positive-measure and Euclidean review of curl-weight.tex

Stack+ packet **663477d4b470d2b4c910c591a2b26f0d79ec98302a3202a9e8e84105d04a512c** verified. The source SHA-256 was **e162e18fb518c5feecfbd5b48f4bed90cd8e6026dcbc261c94719d957ef1b8ae**.

**Decision.** Sections 5–7 pass. The additional stronger constants below can be used independently. The selected continuum application retains its stated charge, domain and cyclicity hypotheses. No lower bound for a theory’s own mass has been derived by checking a Wilson upper estimate.

## Energy reduction

The weighted supremum comparison uses $x^N e^{-2\sqrt x}\le N^{2N}e^{-2N}$ for $x\ge1$. For $x<1$ monotonicity of $M$ suffices. In the truncated argument with $B$ fixed the discarded exponential envelope is $o(a^5)$, since on $ax>B$ its exponential decreases faster than any power. The selected near-maximizer satisfies $M(s)>u_6s^6/(2a)$, so boundedness of $M$ on $(0,B]$ implies $s\to0$. Thus the truncated proposition applies even for initial polynomial exponent larger than six. The square factors and the inequalities $1+E/a\le2x$ on $E<ax$ give the constants printed in §5.

In the all-scales conclusion the logarithm of $K_N$ grows as $O(N\log N)$ and that of the reciprocal comparison constant grows as $O((N\log N)^2)$. For $N$ as specified this cost and $D=20\ell/N$ are both $O((\ell\log\ell)^{2/3})=o(\ell)$. The tail beyond $x=e^D$ is $O(e^{-20\ell})$ by monotonicity of $(1+ax)^p/x^N$. At the endpoint $ax=s$ one still has the open energy cut defining $V(s)$. Acting on the vacuum the spatial derivative is multiplication by one momentum component, giving the factor $2s$ in the final comparison. Rescaling the length unit by $B^{-1}$ scales the stress as dimension four and its derivative as dimension five, as required by the angular normalization.

## Polarization and truncation

The null little group acts by unipotent transformations on a finite-dimensional tensor space. Invariance of the positive form on its range makes those transformations unitary in a suitable inner product, hence identity. In the symmetric two-tensor fixed space only the metric and $p\otimes p$ survive. Conservation kills the metric and the curl kills $p\otimes p$. The scalar mixed term at positive mass is longitudinal as well. For timelike $p=(E,\mathbf p)$ the spatial boost block adds $\mathbf p\otimes\mathbf p/(\sqrt{\sigma}(E+\sqrt\sigma))$ to the identity. The longitudinal part again drops out. The rest-frame covector for curl $ij$ is
\[
    \sigma^{-1/2}\operatorname{sym}
         \big(\mathbf p\otimes(p_i e_j-p_j e_i)\big).
\]
Its trace is zero and its squared norm is $|\mathbf p|^2(p_i^2+p_j^2)/(2\sigma)$. Summing over $i<j$ gives $|\mathbf p|^4/\sigma$. Shell integration gives $4\pi k^2\,dk/(2(2\pi)^3E)=k\,dE/(4\pi^2)$. The $00$ test projects the tensor $\mathbf p\otimes\mathbf p/\sigma$ with squared norm $2k^4/(3\sigma^2)$. Positivity and finiteness on the bounded annulus imply the finite inverse-square moment. These calculations do not require an absolutely continuous invariant-mass measure.

The substitution $E=ax$, $\sigma=a^2z$ in the truncated energy lower bound produces exactly the kernel $W(z)$ multiplying $\sigma^{-3}d\rho_2$. Extending the upper endpoint to infinity is legitimate for an upper bound by positivity. The printed estimates for the small- and large-$z$ parts and the integrated kernel $3/2$ are correct. The contribution of $\sigma<u$ must be retained. The stated choice $v=B^2(u/B^2)^{1/3}$ gives the lower coefficient $8\pi^2\gamma/9$ after division by $\log(B^2/u)$. Gapped support begins at or above $m^2$, so both stated expressions then tend to zero.

### Sharper independent constants

One may instead integrate $W$ directly. In terms of the ordinary beta integral,
\[
   \int_0^\infty W(z)\frac{dz}{z}
   = B(2,7/2)B(10,2)=\frac2{3465}.
\]
The inner integral in $z$ at fixed $x$ is over $[0,x^2]$. Also $W(z)\le z^2 B(6,6)=z^2/2772$. Replacing $(1+x)^{-12}$ by $x^{-12}$ and substituting $y=z/x^2$ gives $W(z)\le B(3,7/2)/(2z)=8/(693z)$. In the direct integrated estimate take $v=B\sqrt u$. The leakage is then $O_B(1)$ by the same inverse-square moment, which suffices after logarithmic normalization. Thus the separate moment and window coefficients can be taken as $3465\pi^2\gamma$ and $(693/2)\pi^2\gamma$ respectively.

The loss of half the logarithmic interval in the first of these sharpened constants is sharp for the bare convolution plus finite inverse-square moment. To see why, let $B=1$, $y=-\log\sigma$, $\tau=-\log a^2$, let $\mu$ be the image of $\sigma^{-3}d\rho_2$, and put $K(z)=W(e^z)$. On either side of zero this kernel is comparable to $e^{2z}$ for $z\le0$ and $e^{-z}$ for $z\ge0$. For the lower bounds restrict the $x$ integral to $[2\max(1,\sqrt{e^z}),3\max(1,\sqrt{e^z})]$. They hold with the truncated energy upper endpoint as well when both $a$ and $\sqrt\sigma$ are below $1/3$.

Start with constant density $C>4\pi^2\gamma/\int K$ on $y\ge0$. Delete intervals $[t_n/2+\log t_n,t_n)$ and at $t_n$ add masses $e^{t_n}/t_n$, with $t_1$ sufficiently large and $t_{n+1}>e^{2t_n}$. Then $\int e^{-y}d\mu<\infty$. For $\tau\le t_n$ the deleted contribution is at most a constant times $\min(1,e^{2(\tau-t_n/2-\log t_n)})$, whereas the atom contributes at least a constant times $e^{2\tau-t_n}/t_n$. For $\tau\ge t_n$ use the bound $O(e^{t_n-\tau})$ for the deletion and the lower bound $c e^{t_n-\tau}e^{t_n}/t_n$ for the atom. Thus each deletion is offset, and the initial positive-density convolution tends to $C\int K$ even with the energy truncation by dominated convergence. Immediately before $t_n$ the cumulative density divided by $t_n$ tends to $C/2$. Between successive atoms the lower limit is at least $C/2$ because each removed interval has relative length at most half and every earlier deletion is more than compensated in total mass. This control only concerns the positive-measure inference. It is not a construction of a stress tensor satisfying the preceding operator assumptions.

## Euclidean test and matching

The reflected mixed curl carries a positive sign after the two Wick factors and odd reflection are combined. At fixed $E$, $a^2\int_0^\infty t^{11}e^{-(a+E)t}dt/11!=a^{-10}(1+E/a)^{-12}$. Removing $t<t_0$ costs at most the printed finite-mass error. The tail in the averaged Abel argument is bounded using monotonicity and $t^{-2}(1+a_R t)e^{-a_R t}$. Taking $a_R=(\log(R/t_0))^2/R$ makes it smaller than every power of $R^{-1}$ and retains the full logarithmic interval. This removes the factor $1/2$ in both Euclidean conclusions.

For a smooth pair, $G(t)\le F(3t/4)$ and the manuscript’s lower bound for $tE\le1$ is correct. A stronger bound follows by restricting instead to $6\le q=(a+E)t\le8$. The cone and the spatial support give $|\widehat g(t\mathbf p)|\ge\cos(1)>1/2$. The positive time average and $e^{-at}$ give at least $e^{-5q/4}$ for the remaining factors. The replacement constant in the smooth Abel formula is therefore $e^{-10}(8^{12}-6^{12})/48$.

I checked the source interface at revision 319ecd5274241200b27bb5b143a59133fd670ea6. EveryPhase/Tensor uses $-\zeta_a\zeta_b$ with $\zeta_0=-i$ and spatial factors one. EveryPhase/Charge.Season and Reservation implement the compact real time test and strictly spacelike complement. EveryPhase/Implement.Force includes the orbital action and the derivation on compact words. EveryPhase/Pack, Projection and Surjective attach the copy estimates, heat action and ordered vectors to the indicated construction. The extra point-form, locality and domain premises remain explicit. Spec/Closed places the designated character in a single Final witness, and Extraction/Limits retains the mesh-first smear convention. The smooth joint test for fixed $R$ has disjoint supports after the derivatives are moved to the profiles. The outer limit $R\to\infty$ is taken after selection. This identifies the correct order without using a pointwise conclusion from a mixture average.

## Finite controls

The following standard-library script independently checks 78 rational boosts and 216 nonzero curl contractions, three beta-integral values, and both smooth multiplier estimates. Substituting the stated massless scalar density gives $F(t)=6t^{-10}/\pi^4$, a direct test of the measure and time conventions.

```python
"""Rational boost and Mellin normalization controls for curl-weight.tex."""
from fractions import Fraction as F
from itertools import product
from math import comb,cos,exp,factorial


def projector(a):
    return sum(((a[i][j]+a[j][i])/2)**2 for i,j in product(range(3),repeat=2)) \
            - sum(a[i][i] for i in range(3))**2/3


def tensor(n,m):
    # Rational hyperbolic coordinates p/m = 2 n / (1-|n|²).
    q=sum(x*x for x in n)
    p=[2*m*x/(1-q) for x in n]
    e=m*(1+q)/(1-q)
    k2=sum(x*x for x in p)
    assert k2+m*m==e*e
    a=[[p[i]*p[j]/(m*m) for j in range(3)] for i in range(3)]
    assert projector(a)==F(2,3)*k2*k2/m**4
    D=[[[p[i]/m*((j==l)+p[j]*p[l]/(m*(m+e)))
         for j in range(3)] for i in range(3)] for l in range(3)]
    total=0
    hits=0
    for i in range(3):
        for j in range(i+1,3):
            curl=[[p[i]*D[j][k][l]-p[j]*D[i][k][l]
                   for l in range(3)] for k in range(3)]
            assert sum(curl[k][k] for k in range(3))==0
            weight=projector(curl)
            total+=weight
            if weight:
                hits+=1
    assert total==k2*k2/(m*m) and hits>=2
    # Omitting a spatial curl orientation would lose positive weight.
    return hits


def beta(m,n):
    # Exact integral of x^(m-1)(1-x)^(n-1), positive integer n.
    return sum((-1)**j*comb(n-1,j)/(m+j) for j in range(n))


def checks():
    total=hits=0
    for n in product((F(-1,5),F(0),F(1,4)),repeat=3):
        if any(n):
            for m in (F(1,100),F(1),F(3,2)):
                hits+=tensor(n,m)
                total+=1
    assert beta(F(6),6)==F(1,2772)
    assert beta(F(7,2),3)/2==F(8,693)
    assert beta(F(7,2),2)*beta(F(10),2)==F(2,3465)
    assert factorial(9)*beta(F(7,2),2)/(4*960)==6
    # After factoring out pi^-4, the free scalar gives F(t)=6 t^-10.
    assert exp(-5/4)*cos(1/8)**2>0.1
    assert cos(1)**2>0.25
    improved=exp(-10)*(8**12-6**12)/48
    original=exp(-1)*(1-2**-12)/120
    assert improved/original>10**7
    print(total,hits,"boost/curl contractions")
    print("Mellin mass 2/3465, smooth multiplier refinement",improved/original)


if __name__=="__main__":
    checks()
```
