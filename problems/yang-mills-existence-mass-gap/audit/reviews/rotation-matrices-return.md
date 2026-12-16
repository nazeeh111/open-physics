# Independent review of angular closure

Stack+ packet **322c6c7d36e22a65302771129e62b79f43c8d93d2156461c6feed976d332a402** verified. Manuscript SHA-256 **9f18e216b1cc83eab34fbef16ecb2b8ae77bb2b996e4c366c173369bb5c50989**.

**Decision.** Sections 4 and 5 pass with their stated hypotheses. The matrix estimate is valid even when the minimizing index needed in the second estimate is $d-1$. For finite-multiplicity rigidity the common core, tensor implementation and measure-class assumptions are substantive. A strengthening to infinite multiplicity with bounded operators on each fiber is possible.

## The matrix theorem

The orientation changes preserve the cyclic structure constants, so we may take the largest signed eigenvalue of $Z$ equal to $M$. Both errors for $Y$ have norm at most $2D$. Partial trace cancels the square of each entry internal to the first $r$ rows, giving $2S_r\le\sum_{i\le r<j}|Y_{ij}|^2$. For $i<j$, if the sum of the positive excess gaps is nonzero, it is bounded by $\lambda_i-\lambda_j-1$ from above. Squaring and summing over $r$ charges each matrix entry at most its full squared error in $[Z,Y]-Y$. Summing row norms through $R$ gives $2RD^2$ after division by two. Negative $S_r$ cause no difficulty.

The lower bound $S_r\ge r(\delta+(d-r)/2-V_r)$ follows by summing $\lambda_i\ge M-(i-1)-U_{i-1}$. If $\delta>0$, $V_d\ge\delta$ by the full trace, ruling out $d=1$. Up to but excluding the first crossing of $\delta$ by $V_k$, the lower bound implies $2S_r\ge r(d-r)$. The decreasing multipliers $(1-r/d)/\sqrt{r(d-r)}$ dominate the corresponding $k$ factors. Cauchy–Schwarz with these weights and summation by parts reduce to the stated sum of reciprocals, with the factor two absorbed by symmetry. The integral of the convex summand on $[r-1/2,r+1/2]$ bounds that term, and the full integral is $\pi$. For the second estimate include the first crossing by $U_l$ since $U_{r-1}<\delta$ there. The positive summands $r(\delta-U_{r-1})u_r^2$ have the required bounds by $S_r u_r^2$. The integral upper bound uses only the last partial interval up to $\delta$, so the crossing overshoot is harmless. Squaring $(2/3)\delta^{3/2}\le2D\sqrt{2(d-1)}$ gives the constant $18$.

The proposed spin examples give exactly $D=j(t^3-t)$ for $t>1$. The excess $D/t=j(t^2-1)$ dominates the smaller of the two rates with the claimed constant. For $t\ge\sqrt2$, $(D/t)^3=D^2 j(1-t^{-2})\ge D^2(d-1)/4$. For $1<t\le\sqrt2$ the excess is at least $D/\sqrt2$.

## Boost test and extension

On the invariant domain the mixed commutators enter twice and the subtraction removes just one copy. Thus $X_i=-D_i$ has the stated defect. Each finite-dimensional stratum is preserved by boosts up to null sets. Along divergent $m$ the cube-root error is $o(m)$ on such a stratum, excluding a uniform $\theta<1$. Intersecting the conull sets for the countable boosts then gives the claimed six zero components by addition and subtraction. In the exact case the maximal multiplication operator for each defect is closed and its kernel contains the dense domain. No comparison of non-invariant products of unbounded matrices is required.

Here is an independent extension suggested during review. Require instead bounded Hermitian operators on each fiber, possibly of infinite dimension, and an additive error bounded on each of the indicated boost sequences. Pull back by a boost along axis 3 with one fixed sign. Divide the three spatial components by $\cosh y$. They converge in norm to $(U,V,0)$ because the unscaled third component $Z$ is constant. Dividing the third defect by $\cosh^2 y$ gives $[U,V]=0$. Dividing the others by $\cosh y$ gives
\[
 \|[Z,U]+iV\|,\quad \|[V,Z]+iU\|
        \ \le\ \theta\max(\|U\|,\|V\|).
\]
A joint approximate eigenvector sequence for any point of the joint spectrum of the commuting self-adjoint operators kills both commutator expectations because $Z$ is bounded. The maximum absolute joint coordinate attains $\max(\|U\|,\|V\|)$ on the compact spectrum, so $\theta<1$ implies $U=V=0$. Both signs and all axes finish the argument. The paper's authoring agent subsequently gave a quantitative version. For a bounded triple let $B$ denote its smallest norm and $M$ its largest. Conjugate the extreme generators by the remaining one. The difference of the small component at $t$ and $-t$ cancels its initial cosine term. Integrating the two commutator remainders gives $M\sin t\le B+D(\sin t+1-\cos t)$ for $0<t\le\pi/2$. Taking $\cos t=D/(B+D)$ or the endpoint limit gives $M\le D+\sqrt{B(B+2D)}$, sufficient since $B$ remains bounded along each such boosted sequence. Neither extension covers unbounded individual fiber generators without more work.

An instructive control is a commuting scalar shift with $D=M$ after every boost. This defeats a version with $\theta=1$. A noncommuting pair of leading Pauli components gives quadratic defect growth. The tests below passed 320 exact prefix tables, 1024 anisotropic spin triples and 80 two-sign boost controls. They test finite algebra and do not imply physical gap or tensor identities in an interacting theory.

```python
"""Exact controls for the matrix estimate and both boost scalings."""
from fractions import Fraction as F
from random import Random

rng = Random(0x4B9498)


def prefix(d):
    lam = sorted((rng.randrange(-32, 33) for _ in range(d)), reverse=True)
    y = [[rng.randrange(32) for _ in range(d)] for _ in range(d)]
    u = [max(lam[i]-lam[i+1]-1, 0) for i in range(d-1)]
    wt = [[(lam[i]-lam[j]-1)**2*y[i][j] for j in range(d)]
          for i in range(d)]
    # y[i][j] denotes a squared modulus.  Choose an upper bound for
    # half the diagonal commutator errors, then test every prefix.
    diag = [sum(y[i][j]-y[j][i] for j in range(d)) for i in range(d)]
    e2 = max(abs(2*lam[i]-diag[i]) for i in range(d))
    assert sum(2*x-e2 for x in lam) <= 0
    s2 = lhs = rhs = 0
    for i in range(d-1):
        s2 += 2*lam[i]-e2
        lhs += s2*u[i]**2
        rhs += sum(wt[i])
        assert lhs <= rhs
        for j in range(i+1, d):
            assert sum(x*x for x in u[i:j]) <= (lam[i]-lam[j]-1)**2


def spin(d, t):
    j = F(d-1, 2)
    err = j*(t**3-t)
    val = err+t**2*j
    excess = val-j-err
    assert excess == err/t
    assert 4*excess**3 >= min(err**3, (d-1)*err**2)
    assert excess <= err
    assert excess**3 <= 18*(d-1)*err**2
    for r in range(1,d+1):
        # Raising matrix t L_+ has squared entry t² r(d-r).
        diagonal = t*t*(r*(d-r)-(r-1)*(d+1-r))
        assert diagonal == 2*t*t*(j+1-r)
        assert diagonal-2*(err+t*t*(j+1-r)) == -2*err


def boost(n):
    # cosh and sinh at n log 2. Commuting scalar shifts saturate e=m.
    c = F(4**n+1, 2**(n+1))
    s = F(4**n-1, 2**(n+1))
    assert c*c-s*s == 1
    b, e = 7, -7
    plus, minus = c*b+s*e, c*b-s*e
    assert plus == F(7, 2**n) and minus == 7*2**n
    assert (plus+minus)/(2*c) == b and (plus-minus)/(2*s) == e
    # Noncommuting limit c sigma_x, c sigma_y, 0. Third defect alone
    # has norm 2 c², overshooting every m + constant asymptotically.
    assert 2*c*c/c >= 2**n


if __name__ == "__main__":
    for _ in range(320):
        prefix(rng.randrange(2, 35))
    for d in range(2, 34):
        for r in range(32):
            spin(d, 1+F(2**r, 97))
    for n in range(1, 81):
        boost(n)
    print("320 exact prefix tables, 1024 spin triples, 80 two-sign boosts passed")

```

## Revision check

I verified the successor Stack+ packet **f8ab2a78c57ebf38a7f15a743754e0333bca94916682f757b5e4fefde831bd81** and manuscript **88096f0307aaa3c271bc9fdffbd30113b77d6181e2a37104af278bbf9954f28c**. Sections 4.1 through 5.1 pass. With conjugation by $e^{-itY}$, $-i[Y,Z]=X-A$ and $-i[Y,X]=-Z+C$ give the displayed propagator. Both time signs cost $D(\sin t+1-\cos t)$, with the $b=0$ limit giving $M\le D$. The anisotropic spin example has squared ratio $t^2/(2t^2-1)$. The longitudinal norm is fixed at each initial fiber and the other two pullbacks are sums of $e^{\pm n}$ times fixed bounded operators. Thus the dichotomy required for the weaker sequence hypothesis holds, even without a common bound over initial fibers. In the endpoint example each Lorentz map induces an isometry of the two negative-definite perpendicular spheres, preserving their normalized measures. The spatial components of $p\wedge s$ transform as the vector $\mathbf p\times\mathbf s$. On the invariant smooth compactly supported core the mixed brackets have the stipulated signs by differentiating the inverse pullback. For each nonzero spatial $\mathbf p$ the choices $s=(0,\mathbf s)$ with $\mathbf s$ a unit vector perpendicular to $\mathbf p$ give nonzero spatial wedge, hence so does a relatively open set of positive round measure. The commuting multiplication shifts give exactly $e=m$. This tests sharpness under the representation assumptions and makes no claim of a local stress realizing the endpoint.
