# Independent review of shell transmission and the physical threshold

Verified Stack+ packet **64801e502965a868a2a2422dbe605c8c1f8a69290ae0ffd68d502bff508e98bb**. I checked shell-transmission.tex at SHA-256 **ed3fb14731266937b596bdf00858b8bbecaa0d9384bad04eb71a3bf4343ccc12**.

**Decision.** Sections 1–7 pass. The strict positivity of the proposed excess is conditional. Neither the finite-phase information inequality nor a single-shell observation proves strict loss. The comparisons, if verified on one selected Wilson law, identify its limiting logarithmic profile with the designated physical spin-two threshold.

## Selected law and assumptions

I checked the stress comparison in spin-two.tex §§1–3, the transverse observable and ties in wall-prediction.tex §§2,5, the rates in phase-blocks.tex and central-repairs.tex §§4–5, and the selected finite-interior bound in collar-information.tex §2. The Ward assumption carries the essential density and local charge requirements. The argument explicitly retains the same representation and uses the actual laws after selection, including zero character probability. The common extraction for all fixed data and subsequent choice of $r(t)$ are compatible. Each shell at a given $t$ is in the limiting law at that level. The argument makes no diagonal finite-volume convergence claim.

With $q=|\mathbf p|^2$, $v=|e_1\times\mathbf p|^2$, the transverse tensor has eigenvalues $qv/2,-qv/2,0$. The projected weight is $q^2 v^2/2$ and is unchanged by the spatial block of a standard boost from rest. The scalar, vacuum and null terms vanish separately. Every positive tangential momentum in the chosen direction is seen near every positive mass of the spin-two support. At an unattained zero threshold one takes masses in support approaching zero first and momentum neighborhoods of strictly positive radius for each such mass. The nonzero complement with simple vacuum and nonnegative generator gives a positive spectral vector in some finite interval by countable exhaustion.

The mark matching uses the law of both marked products and joint insertions. The finite selection bounds use $b_r H_r$ for the localization scale and $b_r H_r^{1/4}$ for the collar scale, so the relaxation in the manuscript is in the correct direction. The number of links in the collar comparison is finite, and the other side may be infinite in the selected-law version. The spatial offsets of the two-point comparison can be arbitrary grid displacements, including coordinate ties.

## Rates, projections and weights

The overshoot of the first admissible level is at most $O(\log\log t)$, since the previous inverse spacing is below the prescribed cutoff. For either value of $\alpha$, $b_r\sim (s_0/\alpha)\log t$ and
\[
 \Lambda_r/t\ \ge c\, H_r^{5/3-\alpha}/B_r^\alpha\ \longrightarrow\ \infty .
\]
All fixed finite moment constants with $\log C_r\le b_r^{1+o(1)}$ therefore cost $e^{o(t)}$. The physical width is one and the placement margin at the source is more than nine. Distances in these assertions are in units $a_0=1$.

The conditional total variation estimate follows by applying Hölder to the absolute variation bounded by the sum of the two conditional laws, then Cauchy–Schwarz to the fourth moment and the cube of the variation. Averaging gives exactly the factor $2\|Z\|_4\mathcal T^{1/4}$ in the stated norm convention. Each $G_{j+1}$ is measurable on $O_j$ including the initial step. Projection onto an earlier shell after applying the comparison to $I_j\cup J_j$ uses a subset of the latter, so the telescoping proof is valid. The same proof stopped at any lag gives the comparison used in §8.

The Gaussian’s Fourier factor has its positive peak at $\mathbf k$, with exponential scalar $e^{wt}$. The completed square has $w=p_0+1/(4\eta)$ and peak displacement $1/(2\eta)$, in momentum units. The physical radius $t\sqrt{\log(2+t)}$ permits the stated removal of the spatial truncation. At momenta larger than $\pi/(2a)$ one must use the heat factor because the nonzero images can equal the peak. The cost $O(e^{2wt-\pi/(4a)})$ is smaller than every fixed exponential in $t$ for the chosen level, including $\alpha=1$. Conjugation at reflection gives $|W_t|^2$ and the one-sided test is insensitive to reversing all momenta.

For $d=n(t-j)+O(1)$ the initial heat unit produces the finite positive measure $e^{-E}d\nu$. The remaining energy coefficient is nonnegative even at the boundary $j=t$. The infimum argument uses approximation on bounded open sets of positive measure, so no atomic weight at the threshold is necessary. The filtered minimizer is strictly positive and unique. At $M_2=0$ it equals $p_0+\sigma/(2\eta)$. At $M_2>0$ it stays above or at this lower bound, with the physical energy strictly larger, uniformly by compactness. Differentiating the envelope gives $-\Gamma'=D$.

At every radius the localized test on the near face of the shell has margin at least $1/2-a/2$ before the localization radius of $1/8$ is used. The upper test reflects at $8-j$, leaving a positive margin for the shell as well as the reflected source. The two separation lengths differ by a bounded correction after the factor of two. Thus both logarithmic bounds converge to $-\Gamma$ with the same denominator $t$. The endpoint $t+1$ has exponent $w$ by the source pairing. Compactness of the index ratio upgrades convergence to the claimed uniformity and gives nonvanishing. The interval masses telescope to differences of the continuous profile, proving the stated weak convergence. On the full interval $\Gamma(1)=-w$ cancels $\int D_0=w$, including the filtered normalization. An optional sharper §7 estimate follows from the §8 lag identity, which bounds squared diameter by twice the sum of the losses plus a negligible error without the extra factor $d_t$.

## Additional estimate sent to the author

If a single centered source $S$ is held fixed for both smaller and larger radii, the nested exterior conditional expectations $M_j$ have decreasing norms. Suppose $\|M_T\|\ge c T^{-4}$ along an unbounded sequence in one law. Choosing a maximum $k\le T$ of $j^4\log(2+j)\|M_j\|$ gives $k\to\infty$, $\|M_k\|\ge c k^{-4}$ and
\[
  \frac{\|M_h\|}{\|M_k\|}\le
      (k/h)^4\frac{\log(2+k)}{\log(2+h)} .
\]
At $h\ge\lambda k$ with fixed $\lambda>0$ the extra ratio tends to one. Once the selected conditional comparison is available at this entire range of indices it yields a bounded disagreement budget $8\log(1/\lambda)+o(1)$. The author plans a fixed-resolution realization using growing shell widths. This extension is separate from the frozen packet.

## Arithmetic controls

The standard-library check below verifies the polarization at 125 momenta, resolves 15 Gaussian-image tests including the alias peak, compares 396 filtered envelope derivatives, and tests two three-bit laws. The second positive three-bit law has a deliberately nonzero direct-prediction discrepancy. This checks that a zero collar error cannot silently be inserted.

```python
"""Independent controls for the degree-eight polarization, Fourier orientation,
endpoint cost, minimizer derivative and observable conditional norm identity."""
from fractions import Fraction as F
from itertools import product
from math import exp,pi,sqrt
from cmath import exp as cexp


def polarization():
    n = 0
    for p in product(range(-2,3),repeat=3):
        w = 0,-p[2],p[1]
        q=sum(x*x for x in p)
        v=sum(x*x for x in w)
        r = [[2*q*w[i]*w[j]-v*(q*(i==j)-p[i]*p[j])
              for j in range(3)] for i in range(3)]
        assert sum(r[i][i] for i in range(3)) == 0
        assert all(sum(row[j]*p[j] for j in range(3)) == 0 for row in r)
        assert sum(x*x for row in r for x in row) == 2*q*q*v*v
        n += 1
    return n


def aliases():
    # One Cartesian factor, with the scalar exponential divided out.
    eta, p0, t = 1.5, 0.2, 7
    k = p0 + 1/(2*eta)
    count = 0
    for a in (1,.5,.25):
        for p in (k,-k,0,1.2, 2*pi/a+k):
            walk=sum(a*exp(-(a*x)**2/(4*eta*t))*cexp(1j*(p-k)*a*x)
                     for x in range(-500,501))/sqrt(4*pi*eta*t)
            image=sum(exp(-eta*t*(p-k+2*pi*l/a)**2) for l in range(-5,6))
            assert abs(walk-image)<1e-12
            if p==k:
                assert abs(walk-1)<1e-12
            if p==-k:
                assert abs(walk)<1e-4
            if p>2*pi/a:
                assert image>.999999 and exp(-eta*t*(p-k)**2)<1e-4
            count+=1
    return count


def minimizer():
    eta,p0=0.7,0.25
    def test(m,s):
        left,right=p0,p0+1/(2*eta)
        for i in range(80):
            u=(left+right)/2
            der=(1-s)*u/sqrt(m*m+u*u)-1+2*eta*(u-p0)
            if der>0:
                right=u
            else:
                left=u
        E=sqrt(m*m+u*u)
        return (1-s)*E-u+eta*(u-p0)**2,E
    count=0
    for m in (0,0.125,1,10):
        assert abs(test(m,1)[0]+p0+1/(4*eta))<1e-12
        for i in range(1,100):
            s=i/100
            g,e=test(m,s)
            h=1e-5
            d=(test(m,s-h)[0]-test(m,s+h)[0])/(2*h)
            assert abs(e-d)<1e-8
            assert abs(e-p0-s/(2*eta))<1e-12 if m==0 else e>p0+s/(2*eta)
            count+=1
    return count


def projections():
    # Positive and non-Markov perturbations of a three-bit reversible chain.
    points=list(product((-1,1),repeat=3))
    for h in (0,F(1,10)):
        p={(x,y,z): ((1+F(1,2)*x*y)*(1+F(1,3)*y*z)+h*x*z)/8
           for x,y,z in points}
        assert sum(p.values())==1 and min(p.values())>0
        ev=lambda f: sum(v*f(*pt) for pt,v in p.items())
        assert ev(lambda x,y,z:x*z)==ev(lambda x,y,z:x*y)*ev(lambda x,y,z:y*z)+h
        # Thus setting the collar error to zero would fail when h>0.
        D=ev(lambda x,y,z:(z-F(1,3)*y)**2)
        assert 1-D==F(1,9)
    return 2


if __name__=="__main__":
    print(polarization(),aliases(),minimizer(),projections())
```

## Linked revision

The linked Stack+ packet **62fd1cdde284a87400bd6e8119b13909399bf0b08e7cdff9d630740c34f11756** verifies with one ancestor. The source SHA-256 is **3a029bd68db13b37eeebd794c7711b96ce47205c63c3280f822e296fafb92135**. The revised §7 lag argument passes. Every earlier shell lies inside the interior-plus-current shell at every step in the truncated chain. Division by the two norms costs at most an exponential and preserves the negligible uniform error. The number of retained runs is asymptotic to $(v-u)t/d_t$, so the average of the squared diameters is indeed $O_{u,v}(d_t\epsilon_t)$ plus negligible error. The separated statement of the prefactor growth under the §2 displays is unchanged mathematically.
