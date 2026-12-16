# Dilute operations, phases and thermal pressure

I verified Stack+ packet d5015d9a6a029496e1cced638da0750b3afe6fdedea9d0530a418b0ebf1d6206 at SHA 4e59a380c747472173e978112d0de67d143bd8007e8ad3afe077f96bb56f4f89. §§1–3 and 7 pass. The pressure is the logarithm of a normalized transfer trace per original spatial volume. Its inverse-temperature exponent can bound the spectral edge in the specified direction only. The full-support and continuity hypotheses, the admissible family at fixed period, the lower-limit extraction, word density and the common identification with each phase are all substantial. The article states them. No inference about the missing pressure upper bound follows from this audit.

The null-character step is valid. The left spectral variable in §3 is an energy difference, so its negative tail is not excluded at finite period. The next integer moment controls that tail for each targeted moment, and a sufficiently small opposite exponential moment is obtained from the analytic hypothesis by the stated right shift in the vector. Tightness, passage of all fixed integer moments and their uniform bound in the limiting measure then eliminate every open negative-energy interval. Uniform polynomial approximation on the compactified nonnegative spectrum gives both the identity for a compactly supported test and continuity of the relevant character function. A strictly positive value at a point of the support makes its integral positive. No finite volume needs nonzero probability on that particular character. A count of states visible only in the mixed sector would not suffice without this identification.

I supplied a stronger finite-moment argument for §3 to the author. Let $u=e^{-\lambda}$, $\alpha=e^{-b}$ and $\beta=e^{-a}$. Choose $0\le g\le1$ continuous with compact support in $(\alpha,\beta)$ and positive $g(e^{-H_\chi})$ expectation on the word at the selected character. Uniform polynomial approximation on $[0,1]$ and continuity of the zeroth moment give a positive mixed expectation of $g$. Approximate $\sqrt{g(u)/((u-\alpha)(\beta-u))}$, defined as zero outside the interval, by a real polynomial $q$ uniformly on $[0,1]$. The polynomial
\[
                 p(u)=(u-\alpha)(\beta-u)q(u)^2
\]
then has positive mixed expectation and satisfies $p(u)\le2\mathbf1_{(\alpha,\beta)}(u)$ on the whole positive half-line, including all energy differences below zero. The finitely many matched moments through its degree already imply a strictly positive lower bound on the thermal weight of $(a,b)$. This form removes tightness and the use of the analytic bound from the band selection step. That bound is still required later.

In the Wilson realization, the moment of the padded matrix closes at the original period and uses $2Q_j$ separated insertions. The bounded-energy extraction retains the time and spatial actions on the same system, so the cited finite-period locality argument applies. The reflected analytic vector has real central and final gaps $-2\Re z_1$ and $P+2\Re z_n$, respectively. At a matched integer $q$ the half shifts in the norm can be implemented by an overall translation to leave the original grid word fixed and shift its partner by the full integer. The proof must retain the stated mixed heat convergence also under any further subsequence realizing the lower limit. Removal of the cutoff precedes the period limit for each fixed inverse temperature.

The equal-side pressure inequality cancels the leading eigenvalue exactly. Its correction has the factor $t/P$ at fixed $t$ before $P$ grows. The two-level realization saturates the exponent, and an unseen second system lowers it without changing the word representation. Finiteness of the visible threshold uses nontriviality and simplicity of the vacuum in the same phase. A density assertion for a smaller word space would only bound its visible spectrum.

Exact controls below test a continuous atomless mixture with a positive value at the single character $\chi=1/2$. They include 1,542 signed-polynomial evaluations, 24 vanishing negative-frequency outliers, the failure of a positive-square substitute, a first-moment ambiguity and 18 thermal product checks.

```python
"""Exact null-character, negative Liouville, and incomplete-heat controls."""
from fractions import Fraction as F
from math import comb

alpha,beta=F(1,4),F(3,4)
def polynomial(u,m):
    return (u-alpha)*(beta-u)*(4*u*(1-u))**(2*m)

def integral(m):
    # Lebesgue in character chi, u=(1+6 chi)/8 in [1/8,7/8].
    ans=F()
    for j in range(2*m+1):
        pref=4**(2*m)*comb(2*m,j)*(-1)**j
        for k,z in enumerate((-alpha*beta,alpha+beta,-1)):
            n=2*m+j+k+1
            ans+=pref*z*(F(7,8)**n-F(1,8)**n)*F(4,3*n)
    return ans
controls=0
for m in range(1,7):
    mean=integral(m)
    assert 0<mean<=F(1,16)*F(2,3)
    for j in range(257):
        u=F(j,64)
        assert polynomial(u,m)<=int(alpha<u<beta)*F(1,16)
        controls+=1
    for n in range(32,36):
        # Outlier on negative energies of L, with tiny positive mass.
        mass=F(1,2**(n*n))
        value=(1-mass)*mean+mass*polynomial(F(2**n),m)
        assert value>mean/2 and value<mean
    # A positive square alone gives false evidence from outside the band.
    assert (4*2*(1-2))**(2*m)>1 and polynomial(2,m)<0
# Same first heat moment as an interior point, but entirely outside.
assert (F(1,8)+F(7,8))/2==F(1,2)
# One-site transfer with hidden lower level. Tensor powers cancel volume.
nthermal=0
for P in (4,8,12):
    for v in range(2,14,2):
        u=F(2,3)**v
        main=(1+u**2)**(P**3)
        hidden=(1+u)**(P**3)
        assert main<hidden<main*hidden
        nthermal+=1
print("minorant controls and thermal product tests",controls,nthermal)
print("atomless weight at degree 6",integral(1))

```
