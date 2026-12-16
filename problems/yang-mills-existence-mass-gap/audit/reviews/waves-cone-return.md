# Independent review of the finite Langevin propagation estimate

Stack+ packet e520d768808cbb259bed16a40e61e82b637cafb060e46e904aacf5e7f06635a5 in work/wilson-resume verified current at review. I checked the source b25fc5ab210ea03806f829348192877321d6db820b9e92a177b00c4db2bd5845 for Theorem 1.1 and Section 2. These parts pass. The time in this theorem is the wave parameter of the nonnegative weighted generator; any application to physical spectra requires the additional matching estimates.

The weighted one-form Laplacian differs from the unweighted Laplacian by the Lie derivative along $\beta\nabla S$. The corresponding covariant-derivative part is already in the weighted rough Laplacian. The product metric keeps the resulting second-order terms and Ricci tensor diagonal in the link summands. The remaining off-diagonal block is the Hessian mixed derivative. Two insertions of unit length in a unitary trace have normalized absolute trace at most one by the Hilbert–Schmidt inequality. Self-adjointness and the $H^2$ domains are unaffected by the smooth positive weight on a fixed compact torus. The standard exterior derivative intertwining holds on smooth data, sufficient for the wave calculation.

With inner products linear in the second argument the coefficient in the oriented sum is indeed $(1-\cos\theta)(e^{i\varphi\delta}-\cosh(\alpha\delta))+i\sin\theta\sinh(\alpha\delta)$. The given $\varphi$ cancels its linear term. Taylor's integral remainder implies the claimed bound also for large cotangent since the complex phase has modulus one. There is a shorter direct check on the midpoint constant. Each spatial row has two neighbors at displacement one and four at displacement one half, giving $2+4/4=3$. Each temporal row has twelve at displacement one half, giving $12/4=3$. The matrix of squared coordinate differences is symmetric, so its norm is bounded by three from the row sums alone.

The estimate on the imaginary part of either square root of the numerical range gives the lower bounds on both factors $|p\pm i\zeta|$. Their mean square is $|p|^2+|\zeta|^2$. Similarity then gives invertibility including real $p>0$. Multiplication by link weights preserves the fixed-lattice domain. For smooth input the zero-frequency term of the sine quotient is killed by $d_0$, so the differentiated sine wave and each fixed domain norm are bounded in time. Subtracting the unweighted wave makes the initial velocity vanish, preventing loss of a derivative. The two Plancherel integrals contribute the factor $1/(2\sigma)$ and Fourier inversion on the damped, zero-extended solution is valid by continuity and absolute integrability of its transform. Taking $\sigma$ proportional to $\sqrt{\beta}$ absorbs the coupling in the prefactor. The two-support estimate uses the pointwise midpoint triangle inequality and the identity $2\sin^2(u\sqrt L/2)=I-\cos(u\sqrt L)$. The positive Volterra expansion in the second filter uses masses $\lambda^j t^{2j}/(2j)!$ and gives the stated spectral comparison.

I enumerated 7,684 link rows on the 5 and 6 tori with periodic midpoint distances, checked all 18 distinct neighbors and exact squared-distance row sums, checked 5,985 exact Laplace factor inequalities and evaluated 270 Taylor cases numerically. The code is also in work/trace-resume/waves_cone_audit.py.


```python
"""Independent controls for midpoint propagation and real Laplace gaps."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
from cmath import exp
from math import cos,sin,cosh,sinh

def plus(p,i,n):
    return tuple((x+(i==j))%n for j,x in enumerate(p))


def check_grid(n):
    rows=defaultdict(set)
    for p in product(range(n),repeat=4):
        for i in range(4):
            for j in range(i):
                sides=((p,i),(p,j),(plus(p,i,n),j),(plus(p,j,n),i))
                for e in sides:
                    for f in sides:
                        if e==f: continue
                        assert f not in rows[e]
                        rows[e].add(f)
    midpoint=lambda e:2*e[0][0]+(e[1]==0)
    for e,neigh in rows.items():
        assert len(neigh)==18
        dist=[abs(midpoint(e)-midpoint(f)) for f in neigh]
        d2=[min(x,2*n-x)**2 for x in dist]
        assert max(d2)<=4 and sum(d2)==12
    return len(rows)


def check_coef():
    cases=0
    for a in (0.0001,0.01,0.4,1,4):
        for d in (-1,-0.5,-0.2,0.2,0.5,1):
            for theta in (0.001,0.1,0.5,1,2,3,4,5,6):
                phi=-a*cos(theta/2)/sin(theta/2)
                c=((1-cos(theta))*(exp(1j*phi*d)-cosh(a*d))
                   +1j*sin(theta)*sinh(a*d))
                assert abs(c) <= (a*d)**2*exp(a).real + 1e-13
                cases+=1
    return cases


def check_resolvent():
    cases=0
    for s,x,y,t in product(range(2,7),range(-9,10),range(-1,2),range(-10,11)):
        # p=s+it, z=(x+iy)^2 with the cone parameter equal to one.
        square=(s*s-t*t+x*x-y*y)**2+4*(s*t+x*y)**2
        assert square >= (s-1)**2*(s*s+t*t)
        cases+=1
    return cases


print(sum(check_grid(n) for n in (5,6)), "link rows,", check_coef(),
      "Taylor controls,", check_resolvent(), "exact Laplace lower bounds")

```
