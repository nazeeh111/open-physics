# Positive rays, conformal flux and the nearly linear extension

**Verdict.** The conformal flux proposition, signed three-plane corollary, common heat family and added imaginary-time test pass. The last test is an obstruction to the Hilbert-space representation of that particular family. It does not by itself impose the same growth on other choices of endpoint dispersion.

The initial workspace packet is `516dab9cbad9e18f3cd338ffcfd541fe5f7eb1006dc9ab31d044151311b7eee9`, source SHA-256 `22ba28107f4c09347f262225a360c377633f92f6cebb71c4014c328930e87b11`. I also checked the child packet `15646830462c14132d494f5c377f83ed2e12d6b7ebe56cbe6aee5c249cb2bd22`, source SHA-256 `866abac4e85ed15e3528b8a48a6449b298f622b870541068541c7c9b01e3af03`. The two packets have the same initial profile construction and conformal flux calculation.

## Positive line data and the moment test

- The velocity divergence identity follows by differentiating `r³D`; it gives `D′+2(D−P)/r=0`. The endpoints in the support of the profile are harmless because the difference between the second and fourth radial moments is zero. The smooth even quotient at the origin is necessary for the Cartesian tensor. The conservation calculation at nonzero t is integrable across t=0 before integration by parts in velocity, so the vertex introduces no extra current.
- For the null projection the Jacobian is `(1−v₃)⁻¹` on changing time to null parameter. In the first spatial marginal the substitution `v₁=(1−v₃)z` cancels this factor. The plane normal is as in the paper. The two tangential pressures are equal and their sum is `(1−ξ²)F(ξ)`. This gives `(3/2)(1−ξ²)² F(ξ)` for the plane integral before division by the plane measure factor. Inverting and using `dξ=(1+z²)^(−3/2)dz` gives both moment identities. Radial Fourier uniqueness then proves the full two-dimensional law, including positivity. The radius computation has strict inequality at the threshold for a smooth probability density.
- Nonnegative spatial convolution translates the null parameters by the same linear orthogonal map on each ray family. Local Fubini is justified by bounded mass per unit u for the absolute-value measure. The compact Fourier regularization can be chosen with nonnegative Fourier transform by taking a nonnegative bump in the autocorrelation. The two time weights have the same total mass, so even a scale-dependent constant in the second spatial moment cancels. The shifted weight has second time moment larger by exactly b².

## Flux identities and three planes

- For a fixed u the lateral boundary |x|=R in the oriented flux comparison uses `|t|≤R+|u|`. The exterior rapid estimates hold there eventually for v*<1. The side volume, length of the integration interval and quadratic current coefficients cost at most a fixed power of R. On the graph the null conormal is (1,−e), and the spatial measure becomes `dt d²y` with no square-root factor. The oriented endpoint calculation is valid also for negative upper time.
- With `z=(t−u,x)`, `K=2(N·z)z−(z·z)N` has symmetric lower derivative `2(N·z)η` in the convention with a factor 1/2 in symmetrization. Thus the divergence vanishes by conservation and tracelessness. On the graph it is precisely `|y|²N`. The coefficient of u² at t=0 is `(1,−e)` before lowering the index and `(1,e)` afterward. Hence the zeroth and second moments use opposite signs of the spatial momentum as claimed.
- Take e perpendicular to the spatial momentum. For a nonnegative line law, the contribution to the second moment from `|y|<a|u|` is at most `a²u²E`. On a line meeting `|x|≤v′|t|` the maximum of `(v′)²t²−(t−u)²` is `(v′)²u²/(1−(v′)²)`. If v*<1/√2 there is a strict intermediate a<1. The tail over the forced exterior then decays by integration in the three variables (t−u,y). This contradicts a positive quadratic lower bound. The example in Section 2 supplies all speeds strictly above the infimum.
- Corollary 4.2 uses only finite signed integrals. The exact identity `M₂−B² h² M₀ = high−low` with the two positive-part weights has the displayed signs. Averaging the two planes and subtracting M₂(0) costs at most the given small error. Division by h² E_h is valid even when E_h tends to zero. The conclusion A≤B concerns fixed A,B and the same sequence and measures in the four estimates. Setting e perpendicular to the momentum removes the unknown leading correction, and averaging then subtracting cancels the linear and constant terms independently.

## Common heat family

- Both timelike endpoints lie strictly above |k|/2 in energy since v₀<1 and m>0. The upper energy estimate follows from m₀,κ<Λ/4. The difference phase and the sum of the two energies are correct with the stated signs. Gaussian subordination gives a positive convolution measure, and Fourier derivatives at zero give the stated 2l moment bound. The m integral near zero controls every inverse power. With `m=h^(σ−1)z` the exponent is `h^σ(2z+z^(−α))`, with a unique positive nondegenerate minimum. This gives the exact power of h for each I_q and yields ordinary rapid decay of the normalized exterior as claimed.
- In the child packet, the interval `[(1+ε/4)/log h,(1+ε/2)/log h]` lower bound for Z dominates both complementary tails of I_q with any fixed inverse-moment power. This gives `I_q/Z∼(log h)^(−q)` and `−log Z∼2h/log h`. The spreading estimate is `O_l((h log h)^l)`. It is enough for every fixed exterior decay power. No uniformity in l is needed.
- The analytic continuation of the 00 term is positive after angular plane projection when the autocorrelation is taken as above. The marginal F is nonnegative and positive on a closed interval in (0,v₀). Restricting to `r₁m≤|k|≤r₂m` supplies the factor m³ with a strictly improved exponent. Alternatively, the proposed lower bound by `I₄((1−δ/2)h)/Z(h)` is at least `p(h)^4 exp(δ h p(h))` by Jensen under the probability tilted by the heat. The logarithmic asymptotic is exactly `(δ+o(1))h/log h`. For any fixed positive padding a and 0<c<1 the Cauchy bound with the same Z instead has logarithm o(h/log h), proving the stated incompatibility.
- The exterior region in the paper has fixed additive allowance 2h. If one enlarged it to every fixed allowance Ah at one common B, the tail on the two planes ±Ah would be negligible after normalization. This violates the signed-plane corollary when A>B. This final caveat is correct.

## Exact checks

The following standard Python script verifies 343 conformal graph and quadratic-coefficient identities, 2,460 speed inequalities and 4,116 signed-moment identities in exact rational arithmetic. These tests supplement the estimates and the packet's independent scripts.

```python
from fractions import Fraction as Q
from itertools import product
def inner(x,y):
    return x[0]*y[0]-sum(a*b for a,b in zip(x[1:],y[1:]))
e=(Q(3,5),Q(4,5),Q(0))
N=(1,)+e
def K(z):
    return tuple(2*inner(N,z)*x-inner(z,z)*n for x,n in zip(z,N))
count=0
for x in product(range(-3,4),repeat=3):
    v=sum(a*b for a,b in zip(x,e))
    sq=sum(a*a for a in x)-v*v
    assert K((v,)+x)==tuple(sq*n for n in N)
    km,k0,kp=[K((u,)+x) for u in (-1,0,1)]
    assert tuple((a+b-2*c)/2 for a,b,c in zip(km,kp,k0))==(1,)+tuple(-a for a in e)
    count+=1
print('flux',count)
# Polynomial monotonicity and ratio diagnostics
for R in (Q(1,4),Q(1,2),Q(3,4),Q(99,100)):
    for x in range(-20,21):
        for u in range(-7,8):
            assert R*x*x-(x-u)**2 <= R*u*u/(1-R)
print('support',2460)
# Signed moment split and cancellation of the affine offset
for h in (2,4,10,17):
    for B in (1,2,3):
        for coeff in product(range(-3,4), repeat=3):
            mass=sum(coeff)
            second=sum(c*(j*h)**2 for j,c in enumerate(coeff))
            low=sum(c*max(0,(B*h)**2-(j*h)**2) for j,c in enumerate(coeff))
            high=sum(c*max(0,(j*h)**2-(B*h)**2) for j,c in enumerate(coeff))
            assert second==mass*(B*h)**2+high-low
print('signed moment',4*3*7**3)

```
