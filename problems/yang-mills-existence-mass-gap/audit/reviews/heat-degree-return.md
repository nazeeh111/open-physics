# Degree dependence and quasianalyticity review

The complete stress-heat.tex packet **11855fcd5cc771107df9df64a2c24cc1ddd0109e27e87c831b3eb556791ee992** verified. The source SHA-256 is **9ab7812c172be6ed14d2d98a8364da0be26297a9ebc4fe7c4fd79016e14d9eba**.

**Decision.** Sections 4–5 and the leading-coefficient variant pass. The fixed time and the varying tensor quantifiers are essential. A sharpened degree estimate for all the weights follows by the independent argument below.

## Frozen material

The changes $x=hE$, $t=h\sqrt\sigma$ give $2t^3 dt$ on the half-line. Passing to the whole line absorbs this factor two. The inner moments are $x^{9+2k}\mathrm B(k+2,7/2)$, giving the printed expression in factorials. The canonical heat coefficient is $23040/(3840\pi^4)=6/\pi^4$. The phase of the generating function agrees with [DLMF 18.23.7](https://dlmf.nist.gov/18.23#E7), and the common normalization $\pi$ in [18.19.8–9](https://dlmf.nist.gov/18.19#E8) cancels in the probability density. The stated direct generating-function integral independently verifies it. On the disk the Cayley map has positive real part, so the real part of the complex arctangent is bounded. Parseval therefore bounds the kernel by order $\log m$. The short interval around zero has at most half the squared norm if the numerical constant is small enough. The factor $|t|^3$ on its complement and evaluation at zero give the lower fourth power.

Multiplication by $4t^2$ in the orthonormal basis yields the two diagonal coefficients $n^2+(n+1)^2$ and the neighbors $n(n-1),(n+1)(n+2)$. At zero the latter two become $-n^2a_n,-(n+1)^2a_n$ after applying the recurrence, including the initial endpoint. The $L^{-1}\chi'$ terms cancel up to $O((nL)^{-1})$ as stated. The squared second-multiplication norm is $O(L^{-3})$. Interpolation then gives $O(L^{-2})$ before and $O(L^{-4})$ after normalization of the quadratic integral. Rescaling by $1/4$ for the upper weight is in the proper direction. In the additional leading-coefficient condition it is $u=h_0^2\sigma$, so the added coefficient contributes $A(h_0/h)^{4N}$ to the leading order of the dimensionless heat integral. The $u^{N-1}$ subtraction reduces its cost at $h_0$ to $O_A(1/N)$ and preserves the constant term since $N\ge2$.

For §5, the growth bound for $F^{(n)}$ follows by maximizing $t^{2n}e^{-c g(t)/2}$ and paying the integrable second half. The chosen ratios dominate the resulting moments by concavity of the logarithm and the factorial lower bound twice. The Taylor remainder after normalization costs $e^{-q}$, giving the quoted Bang inequality. First crossings on any finite interval contradict divergence of $\sum 1/(q\log q)$. The atom at zero in the density argument prevents loss of the prescribed value, and taking real even parts is valid by symmetry. The reverse direction uses the compact plateau with an additional Fourier zero of order two, which makes division by $W_w(t)$ locally integrable after squaring. Without those translated copies, the squared quotient would diverge as $|t|^{-3}$. The comparisons with the weights $e^{-t^\alpha}$ have the correct ordering. The [Ingham reference](https://londmathsoc.onlinelibrary.wiley.com/doi/abs/10.1112/jlms/s1-9.1.29), [Nazarov, Sodin and Volberg](https://doi.org/10.7146/math.scand.a-14449) and [Lubinsky](https://www.sciencedirect.com/science/article/pii/0021904585900863) match their bibliographic records.

## Independent quantitative strengthening

For $q(x)=x/\log^\gamma(e+x)$, $\gamma\ge0$, or $q(x)=x^\alpha$, $\alpha>0$, take $w=e^{-q}$ and $W=W_w$. Put $R=n^2$ in the logarithmic case and $R=n^{1/\alpha}$ in the power case for the lower estimate. Define
\[
 S_n=1+\int_1^R q(t)t^{-2}dt .
\]
Then the least integral $\int |Q|^2W$ at $Q(0)=1$, $\deg Q\le n$, is comparable to $S_n^{-4}$, with matching real even trials. This gives $(\log\log n)^{-4}$ at $\gamma=1$, $(\log n)^{-4(1-\gamma)}$ for $0\le\gamma<1$, and $n^{-4(1-1/\alpha)}$ for $\alpha>1$. In the other open cases the infimum is bounded away from zero.

Indeed $c|t|^3 e^{-C q(|t|)}\le W(t)\le C|t|^3 e^{-c q(|t|)}$ by the same one-unit interval bound and splitting the exponential. Constants may depend on the weight. For the lower estimate normalize $\int |Q|^2 W=1$ and put $h=1/S_n$. The upper half-plane Poisson integral of $\log |Q|$ majorizes $\log |Q(z)|$ by factoring into roots, reflecting any root in the upper half-plane to its conjugate. At $|z|=h$, $y=\Im z>0$, on the real interval $|t|\le R$ write the logarithm as $\frac12\log(|Q|^2W)-\frac12\log W$. Jensen, extending the first argument by one outside the interval, costs at most $\frac12\log(1+1/(\pi y))$. The second term costs at most
\[
 C-\tfrac32\log h+C y S_n.
\]
For the logarithm use the Poisson identity for $\log|t|$ and bound the omitted tail by $O(y(1+\log R)/R)$. For $q$ use boundedness on $|t|\le2$ and the Poisson density bound $Cy/t^2$ outside.

For $|t|>R$ use the polynomial bound $|Q(t)|\le(C|t|)^n$ in the logarithmic case, from its bounded squared norm on $[1,2]$. In the power case use $|Q(t)|\le(C|t|/R)^n$ from the rescaled interval $[R/2,R]$ and the weight lower bound there. Both follow by choosing $n+1$ sample points in alternating equal subintervals of $2n+2$ pieces, with magnitude at most the corresponding interval's root mean square. Lagrange denominators then have the product lower bound $(c/n)^n j!(n-j)!$ in rescaled coordinates, paying at most an exponential in $n$. The omitted Poisson tail costs $O(yn\log R/R)$ or $O(yn/R)$ respectively, both bounded. In the lower half-plane use reflection. Averaging around the circle, integrability of $\log|\sin\theta|$ and subharmonicity now give $\log|Q(0)|\le C-2\log h$, as claimed after undoing normalization.

For an upper bound put $r_j=2^j$ up to $n$ for logarithmic weights or $n^{1/\alpha}$ for powers. Begin at a fixed sufficiently large $j_0$ and take integers $n_j=\lfloor\epsilon q(r_j)\rfloor$ with fixed small $\epsilon$. Let $2m>\max(1,\alpha)$ in the power case and $m=1$ for logarithmic weights. Use
\[
 B_m(t)=\prod_{l=0}^{m-1}\big(1-t e^{-i\pi(2l+1)/(2m)}\big),\qquad
 Z(t)=\prod_j B_m(t/r_j)^{n_j}.
\]
Then $|B_m(t)|^2=1+t^{2m}$ for real $t$, $B_m(-t)=\overline{B_m(t)}$, the phase derivative is bounded and its value at zero is positive. Thus $A=\Im Z'(0)\asymp\sum n_j/r_j\asymp S_n$ by dyadic summation. The degree of $Z$ is at most $n/4$ when $\epsilon$ is sufficiently small. The sum
\[
 2\log|Z(t)|=\sum n_j\log(1+(t/r_j)^{2m})
\]
is at most $C\epsilon q(|t|)$ for $|t|\ge2$ and bounded for $|t|\le2$. In the range $r_j\ge |t|$ bound the logarithm by $(|t|/r_j)^{2m}$, using $2m>\alpha$ or $2m>1$ to sum the series. In the complementary range sum $C(1+|\log(|t|/r_j)|)q(r_j)$. This is geometric up to that linear factor because $q(2r)/q(r)$ is eventually bounded below by a number strictly greater than one. The phase derivative bound gives $|\Im Z(t)|\le |Z(t)|\min(1,C A|t|)$. Hence
\[
 Q(t)=\left(\frac{\Im Z(t)}{A t}\right)^4
\]
is even, normalized and of the allowed degree. After choosing $\epsilon$ small, its squared integral is bounded by a constant times $\int_0^\infty t^3\min(1,(At)^{-8})dt=O(A^{-4})$. All constants are independent of the heat time after the change of variables. This argument establishes orders and makes no priority claim.

## Controls

The standard-library script checks 50 heat moments, 24 leading-coefficient ratios, 157 recurrence entries and 49 spectral factors.

```python
"""Exact Meixner recurrence and leading-term checks, spectral factor control."""
from fractions import Fraction as F
from math import factorial,comb,pi
from cmath import exp


def moment(j):
    return 960*4**j*factorial(j+4)*factorial(j+1)


def beta(j):
    return sum((-1)**k*comb(j+1,k)/F(7+2*k,2) for k in range(j+2))


def a(n):
    return F(0) if n%2 else F((-1)**(n//2)*comb(n,n//2),2**n)


def multiply(vals):
    out=[F(0)]*(1+len(vals))
    for n,v in enumerate(vals):
        out[n+1]+=(n+1)*v
        if n:
            out[n-1]+=n*v
    return out


def checks():
    assert moment(0)==23040
    for j in range(50):
        assert moment(j)==factorial(9+2*j)*beta(j)
    for n in range(2,26):
        assert 1-F(moment(2*n-1)**2,moment(2*n-2)*moment(2*n))==\
            1-F((2*n+3)*2*n,(2*n+4)*(2*n+1))
    count=0
    for m in (4,18,44,79):
        def f(i):
            return F(1,i+1) if 0<=i<=m else 0
        v=[a(n)*f(n) for n in range(m+1)]
        for n,x in enumerate(multiply(multiply(v))):
            assert x==a(n)*((n+1)**2*(f(n)-f(n+2))+n*n*(f(n)-f(n-2)))
            count+=1
    for m in range(1,8):
        for t in (-2,-1,-.5,0,.5,1,2):
            z=1
            for j in range(m):
                z*=1-t*exp(-1j*pi*(2*j+1)/(2*m))
            assert abs(abs(z)**2/(1+t**(2*m))-1)<1e-12
    print("50 moments, 24 ratios,",count,"recurrence entries, 49 factors")


if __name__=="__main__":
    checks()
```

## General dyadic extension

Linked packet **d404e7348954b00cc3dfb47936ec393340d75ed7c7a9cc9defc294bfc58143d2** for heat-growth.texpart, SHA-256 **cbad525676795d9b842a4fe0e26beb381c8b16af9f95972a64a9f4460c8f0abe**, passes. The largest dyadic $R$ is well defined under eventual increase by the lower ratio $A>1$, and $q(R/2)>n/B^2$ eventually. This single interval ensures $S_n\gtrsim n/R$ and removes the need for choosing an auxiliary $n^2$ radius in the logarithmic case. The lower estimate only requires the large-$t$ inequalities up to constants, so Borel jumps allowed by doubling do not affect it. The upper product uses $B<2^{2m}$ to sum the large radii and $A>1$ for the small radii, including $|t|>R$. Its degree and phase bounds follow exactly as in the independent argument. The floor in $n_j$ is absorbed by the fixed initial choice $\epsilon q(r_{j_0})\ge2$. The specialized rates agree with the preceding cases. This review verifies the generalization, with the original rate argument supplied to the author as recorded above.
