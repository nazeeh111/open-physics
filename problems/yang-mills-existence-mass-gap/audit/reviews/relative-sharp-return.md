# Independent check of the massive spin-two endpoint

I verified Stack+ packet **56f2770c801a98d755fbcb1dc824c89fb938c3c3bd71c665434f132e2876d50c**, with SHA-256 **5356671cdad8d48084468c456806643ea9fb9e718739d9666b4cbabfc734f714** for the manuscript.

**Decision.** The sharpness theorem in Section 6, the abstract and the stated logical connection with the main result pass. The example attains ratio two in the supplied class. It makes no assertion about the sharp ratio in a gapless theory. I did not rely on the paper's numerical or Lean checks.

## Stress and charges

The displayed reference tensor agrees with [Mund, Rehren and Schroer, Corollary 4.2, equation (4.3)](https://arxiv.org/pdf/1703.04407#page=20) for spin two. The sign $(-1)^s$ is positive and the second coefficient is $-s/2=-1$. The projector has rank five at rest. Lorentz boosts preserve the contracted inner product of polarizations, so orthonormality for the double contraction holds at each timelike momentum.

A direct symbol check gives the same result. Use signed four-momenta $p,q$ for phases $e^{ip\cdot x},e^{iq\cdot x}$ and real lower-index polarizations $X,Y$. Put $P=p+q$, $d=q-p$, $c=X:Y$ for the double contraction, and
\[
 M_\rho=P^\alpha(X_{\rho b}Y_\alpha{}^b-Y_{\rho b}X_\alpha{}^b).
\]
After adding both orders, $R_{\rho\sigma}$ has symbol $c d_\rho d_\sigma/2+M_\rho d_\sigma+M_\sigma d_\rho$. Conservation follows from $P\cdot d=P\cdot M=0$. At $q=-p$ this gives $2c p_\rho p_\sigma$, hence the charge of $R_{0\sigma}$ after integrating with the single shell measure is the correct covariant one-particle momentum. At opposite spatial momenta of two creations the nonzero time component of $P$ and conservation make the charge zero. The $\mathcal D_{0\sigma}$ improvements are spatial derivatives and the linear term has zero $0\sigma$ polarization at rest. The use of time-smoothed large-plateau limits is legitimate on finite-particle Schwartz functions, with compact commutator laws obtained by locality. The rapid decrease from smearing energy transfer controls all created momenta given the incoming ones, so these fields act on the stated domain. The fixed-width slab estimate uses a polynomial in spectator count against full spectator heat. Separated Euclidean contractions and the exterior heat on each uncontracted leg make the remaining factors bounded. Higher fixed derivative order changes the polynomial constants only.

## Norms and the sharpness conclusion

The $\mathcal D$ symbol is $P_\rho P_\sigma-\eta_{\rho\sigma}P^2$, with trace $-3P^2$. At $q=p$ the reference term vanishes and the trace of $B$ equals $-24m^2c$ for the two orders combined. Thus the chosen scalar improvement supplies a genuinely nonzero amplitude at threshold. Omitting this improvement would invalidate that particular lower asymptotic. The polynomial quotient in the paper has no singularity at zero and multiplies the trace symbol by $(1-P^2/(4m^2))^j$.

In a ball around rest the Gaussian rescaling of the one-particle norm squared costs $h^{-3/2}$, with nonzero coefficient. Its contribution is orthogonal to the two-particle sector. The squared norm of the trace has two momentum variables, hence $h^{-3}$ before the factor $h^{-2j}$ from the squared multiplier. The scaled polynomial converges to a nonzero multiple of $|\xi-\zeta|^{4j}$. Polynomially bounded amplitudes and the positive fixed mass justify both the dominated convergence in that ball and the negligible outer contribution. Therefore
\[
 U(h)=mh+\tfrac34\log h+O(1),\quad
 U_\Theta(h)=2mh+(\tfrac32+j)\log h+O(1).
\]
An additional energy multiplier in the integrals gives $p(h)\to m$. The reference unit in the logarithms changes only the constants.

## Complete rays

The half-strip continuation in the manuscript needs only fixed-$h$ estimates to identify the total flux. There is also an independent charge calculation using the paper's null Fourier decomposition. For $\lambda=E-\mathbf p\cdot e$ and $k=\mathbf p_\perp$ the Jacobian is $|\partial p_\parallel/\partial\lambda|=E/\lambda$. Since $1/\lambda\le2E/m^2$, after multiplication by any fixed polynomial of symbols and derivatives all active amplitudes extend as Schwartz functions by zero at $\lambda=0$ at fixed $h$. This excludes boundary delta contributions. A single linear leg and two legs with equal signs give zero upon integrating in $s$.

A mixed quadratic term acquires $(2\pi)^3\delta(\lambda-\lambda')\delta^2(k-k')$ upon integrating in both $s$ and $y$. Thus the momenta agree, including energy, and the shift phase $u$ cancels. Only the first part of the reference tensor survives. The mixed kernel for $N^\rho N^\sigma R_{\rho\sigma}$ is $2\lambda^2\delta_{rr'}$ by the preceding formula. The extra shell measure reduces this to $\lambda\delta_{rr'}$ since the measure is $\mathrm{d}\lambda\,\mathrm{d}^2k/(2(2\pi)^3\lambda)$. On spectator sectors this is summed over the active particle in the usual creation-annihilation contraction. The full-plane integral is therefore the mixture expectation of the second quantization of $E-\mathbf p\cdot e$. It is exactly $p(h)$ by rotation invariance of the sum over ordered stress components. This verifies equation (mass) directly, without requiring a uniform-in-$h$ deformation of the full plane.

For the absolute second moment, a derivative in $k$ at fixed $\lambda$ acts on the heat and shift by the factor $-(h+iu)k/\lambda$. The restriction $|u|\le4h$ makes its squared contribution at most a constant times $h^2|k|^2$ near rest. The Gaussian integral gains $1/h$ there. Derivatives on the smooth coefficient and spectator contributions are smaller against $hF(h)^2$. Applying transverse Plancherel to each derivative and Cauchy–Schwarz to the two legs yields the claimed absolute second moment. Replacing the shifted disk weight by $9h^2$ on the whole plane costs at most this moment, including the omitted exterior of the disk, because $9h^2\le |y|^2$ there. The two factors $1/2$ then yield $I(h)=9h^2p(h)+O(h)$.

## Scope and control

The example has $\lim I/(h^2p)=9>-7$ and growth exponent one. Its ratio tends to exactly two with any prescribed nonnegative integral coefficient of the logarithmic excess. Thus a replacement by any finite logarithmic correction would fail by choosing a larger integer $j$. The main theorem's strict comparison remains compatible with this result. Under the main theorem and its flux hypothesis, a ratio strictly above two forces an exponent below one. A conditional application to strict positivity therefore needs the comparison specifically under the alternative $M=0$, plus the rapid growth assumption. For $M>0$, the separate bound $M\le2m$ would imply a positive physical edge with the bounded-energy witness from the spectral projections. None of these statements verifies the necessary flux and growth estimates on a Yang–Mills phase.

The independent rational-arithmetic checks below passed four complete polarization projectors, 100 diagonal charge and null kernels, 100 pair-threshold kernels and 80 further signed pairs.

```python
"""Exact massive spin-two checks at m=1, using rational boosts."""
from fractions import Fraction as F
from itertools import product
from random import Random

I = range(4)
J = range(3)
s = (1,-1,-1,-1)
basis = (
    ((1,0,0),(0,-1,0),(0,0,0)),
    ((1,0,0),(0,1,0),(0,0,-2)),
    ((0,1,0),(1,0,0),(0,0,0)),
    ((0,0,1),(0,0,0),(1,0,0)),
    ((0,0,0),(0,0,1),(0,1,0)),
)
norm = (2,6,2,2,2)
N = (1,0,0,1)


def lower(x):
    return [a*b for a,b in zip(s,x)]


def square(x):
    return sum(a*b for a,b in zip(x,lower(x)))


def shell(t):
    v = [F(i,8) for i in t]
    d = sum(a*a for a in v)
    p = [(1+d)/(1-d)]+[2*a/(1-d) for a in v]
    assert p[0]>0 and square(p)==1
    eps = [[p[i+1]]+[-int(j==i)-p[i+1]*p[j+1]/(1+p[0])
                     for j in J] for i in J]
    out = []
    for b in basis:
        X = [[sum(b[i][j]*eps[i][mu]*eps[j][nu] for i,j in product(J,J))
              for nu in I] for mu in I]
        assert all(sum(p[i]*X[i][j] for i in I)==0 for j in I)
        assert sum(s[i]*X[i][i] for i in I)==0
        out.append(X)
    pi = [[lower(p)[i]*lower(p)[j]-s[i]*int(i==j) for j in I] for i in I]
    for i,j,k,l in product(I, repeat=4):
        projector = (pi[i][k]*pi[j][l]+pi[i][l]*pi[j][k])/2-pi[i][j]*pi[k][l]/3
        assert sum(X[i][j]*X[k][l]/z for z,X in zip(norm,out))==projector
    return p,out


def pair(p,X,q,Y):
    P = [a+b for a,b in zip(p,q)]
    r = lower(P)
    d = lower([b-a for a,b in zip(p,q)])
    M = [sum(P[a]*s[b]*(X[i][b]*Y[a][b]-Y[i][b]*X[a][b])
             for a,b in product(I,I)) for i in I]
    c = sum(s[i]*s[j]*X[i][j]*Y[i][j] for i,j in product(I,I))
    R = [[c*d[i]*d[j]/2+M[i]*d[j]+M[j]*d[i] for j in I] for i in I]
    z = -square(P)
    D = [[(r[i]*r[j]+s[i]*z*int(i==j)) for j in I] for i in I]
    for tensor in (R,D):
        assert all(sum(P[i]*tensor[i][j] for i in I)==0 for j in I)
        assert all(tensor[i][j]==tensor[j][i] for i,j in product(I,I))
    B = [[R[i][j]+2*c*D[i][j] for j in I] for i in I]
    tr = sum(s[i]*B[i][i] for i in I)
    for j in (0,1,4):
        Q = sum((1+z/4)**k for k in range(j))/F(12)
        out = sum(s[i]*(B[i][i]+D[i][i]*Q*tr) for i in I)
        assert out==(1+z/4)**j*tr
    return R,tr


def run():
    shells = [shell(t) for t in ((0,0,0),(0,0,3),(3,-2,1),(-2,-1,4))]
    for p,pol in shells:
        for i,X in enumerate(pol):
            for j,Y in enumerate(pol):
                c = norm[i]*int(i==j)
                R,_ = pair(p,X,[-x for x in p],Y)
                assert R[0]==[2*p[0]*x*c for x in lower(p)]
                clock = p[0]-p[-1]
                nn = sum(N[a]*R[a][b]*N[b] for a,b in product(I,I))
                assert nn/(2*clock)==clock*c
                R,tr = pair(p,X,p,Y)
                assert all(x==0 for row in R for x in row)
                assert tr==-24*c
    rng = Random(0x447)
    for _ in range(80):
        p,X = rng.choice(shells)
        q,Y = rng.choice(shells)
        t = rng.choice((-1,1))
        pair(p,rng.choice(X),[t*x for x in q],rng.choice(Y))
    print("4 projectors, 100 charge and null kernels, 100 threshold kernels, "
          "80 signed pairs passed")


if __name__=="__main__":
    run()

```
