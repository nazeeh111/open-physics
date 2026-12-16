# Local preparations and the vacuum nuclear norm

I verified Stack+ packet bcb720ae06ae5d4708bd5ab9fe71657fc97a2f43892e72fd58e93505bbc43d9e at source SHA 5c1fee0a946a571ed8ac5f390798650f7da0676ef45906a7f466990ecba886ec. §§1, 3 and 5 pass under the stated hypotheses. The response and commutator conditions in the two preparation inequalities refer to an actual family of operators in each system. The nuclear norm bound supplies no comparison of different regulator Hamiltonians or a mass-gap conclusion without an upper bound.

The map from the finite Euclidean index space into the algebra is contractive because $\sum_x\sqrt{p_x}|z_x|\le\|z\|_2$. Composing the defining nuclear decomposition term by term bounds the trace norm of the finite-column map. Its product with its Hilbert-space adjoint is $e^{-\beta H}\rho e^{-\beta H}$, which also gives the trace norm of $e^{-\beta H}\sqrt\rho$. The nonzero eigenvectors of $\rho$ are finite linear combinations of the trial states, so they need only belong to the form domain of $H$. The trace of the last operator is real and nonnegative by evaluating in this eigenbasis. First apply scalar spectral Jensen in each eigenvector, then ordinary Jensen with the probabilities furnished by the positive eigenvalues. The entropy coefficient is $1/2$, and finiteness of the full heat trace is unnecessary. Half the single-site information minus $\beta$ times the single-site energy upper bound is at least $a_j^3/(72C^3)$ at the displayed nuclear threshold. The thermal estimate uses twice this threshold and retains $a_j^3/(36C^3)$.

At fixed $s$ and $R s$ large, centers in the stated cube lie within distance $\sqrt3 R/4$ of the origin and have separation at least $2/s$. The double cones of radius $1/(2s)$ are spacelike separated and contained in the large cone. The limit inferior is taken only after this packing at fixed energy. At logarithmic inverse temperature $U$ the regularity count has denominator $N-3$ from the universal cubic radial exponent. The chosen $N$ makes both $\log a_N^{-1}$ and $U/N$ of order at most $(U\log U)^{2/3}$. The final interval of length $10U/N$ contains regular points since the entire exceptional length to its upper endpoint is at most $(3+o(1))U/N$. The first assertion uses a fixed $N$ and only a constant translation of logarithmic time.

For the operational statement each sign has nonnegative energy and their average tends to zero. At least one sign produces the required probability change by a triangle inequality. Conversely the stated gap and simple vacuum control the distance up to phase by $\sqrt{2E/m}$, uniformly for all effects. The thermal and nuclear estimates distinguish a finite-volume trace from a local infinite-volume vacuum map throughout.

The script below includes 1,254 two-level trace checks with 810 strict noncommuting cases. Doubling the entropy coefficient fails in 776 cases. It also tests 90 exact contrast thresholds and 5,040 piecewise-linear envelope intervals.

```python
"""Scalar and genuine noncommuting two-level checks for vacuum preparation."""
from fractions import Fraction as F
from math import exp,log,sqrt

tested=bad=noncomm=0
for j in range(1,20):
    p=j/20
    ent=-p*log(p)-(1-p)*log(1-p)
    for k in range(11):
        c=k/10 # squared cosine of angle between energy and rho bases
        r11=p*c+(1-p)*(1-c)
        r22=1-r11
        for betaE in (0,.1,.5,1,3,9):
            y=exp(-betaE)
            # Two singular values of diag(1,y) sqrt(rho).
            trnorm=sqrt(r11+y*y*r22+2*y*sqrt(p*(1-p)))
            traced=((c+y*(1-c))*sqrt(p)
                   +(1-c+y*c)*sqrt(1-p))
            bound=exp(ent/2-betaE*r22)
            assert trnorm+1e-12>=traced and traced+1e-12>=bound
            bad+=int(trnorm+1e-12<exp(ent-betaE*r22))
            noncomm+=int(trnorm>traced+1e-8)
            tested+=1
assert bad and noncomm

count=0
for c in range(1,10):
    for i in range(1,2*c+1):
        a=F(i)
        energy=a*a/(6*c)
        info=a**3/(18*c**3)
        assert info-F(a,6*c**2)*energy==a**3/(36*c**3)
        assert info/2-F(a,12*c**2)*energy==a**3/(72*c**3)
        count+=1

# Repeated slopes -7 then -3 have mean -4 over four periods, B(0)=0.
# Supremum A at integer times equals max of B(u), A(u-1)-N.
slopechecks=0
for n in range(6,27):
    b=0
    envelope=0
    length=F()
    for u in range(1,241):
        decay=7 if u%4==1 else 3
        diff=envelope-b
        if diff>0:
            length+=min(F(1),F(diff,n-decay)) if n>decay else 1
        elif decay>n:
            length+=1
        b-=decay
        envelope=max(b,envelope-n)
        assert (n-3)*length+3*u<=-envelope<=-b
        slopechecks+=1
print("trace checks, strict noncommuting, doubled-entropy failures",
      tested,noncomm,bad)
print("response constants and envelope intervals",count,slopechecks)

```
