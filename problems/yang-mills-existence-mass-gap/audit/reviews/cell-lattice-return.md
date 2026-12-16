# Independent lattice check and a sharp local pressure estimate

The Stack+ packet **7829f3cacbcf76bdc3c471e392c8109b8a5a6fe71464f66a48ed228627db0246** verified. The manuscript SHA-256 at review was **2104f407d6a5cdf4606836b652e6cd7f0bcf36868883164eeac89107d1a06e9a**.

**Decision.** The lattice reduction, pressure identity, saturation example and boundary alternative in Sections 1, 2 and 5 pass. The further estimate below allows the large-volume normalization to be replaced by a sufficient bound using only the marked small cube and the two unmarked small cubes of sides $2b$ and $4b$. The factor in the general pressure comparison is sharp in the class of symmetric partition functions with positive finite transfers in every direction at all integer lengths. No assumption of a small normalized Yang–Mills stress integral follows from these statements.

## The lattice reductions

A site cut has the tangential links as its only variables shared by two incident time layers. Plaquettes entirely in the cut can use square-root weights in both layers. A temporal link with an endpoint on the cut is internal to precisely one of those layers. The kernel for a layer with fixed boundary values is bounded on a product of probability spaces, hence Hilbert–Schmidt. Reflection with conjugation gives the adjoint even for a nonsymmetric and complex marked function. Taking the trace of the $2m$ layers uses only cyclicity, Fubini and trace-class products. Hölder with exponent $2m$ in each factor gives roots of traces of positive powers after reflection. For a common tangential link, both neighboring marked functions are evaluated at the same fixed value in this calculation. There is no independence requirement along the cut.

The four successive reflections commute on link arguments, including reversal by inversion. They replicate each occupied cube with exponent $1/(2m)^4$. Vacant cubes cancel the corresponding fraction of the denominator. In each direction reducing the pattern of $2m$ copies to two uses $\operatorname{Tr} A^m\le(\operatorname{Tr} A)^m$ for a positive trace-class $A=K^*K$. After four reductions the numerator power is $m^4/(2m)^4=1/16$. The denominator power per occupied cube is $1/(2m)^4$. This is precisely the claimed pressure correction, in lattice units with all couplings held fixed.

For the partial periods $Z^{(i)}$ each one-step transfer is at the corresponding transverse lengths. Its ground term cancels in $\log Z^{(i)}-m^{-1}\log Z^{(i+1)}$. Summing with weights $m^{-i}/16$ gives $b^4(p_{2b}-p_L)$, including the last term with weight $m^{-4}/16$. Each bracket is nonnegative by the same power inequality and at most $\log W_i(2b)$. The positive powers in this calculation concern unmarked transfers. They do not require positivity of any individual marked kernel.

For a faithful unitary representation the normalized real character is the normalized character of its realification. The exponential Wilson kernel has strictly positive coefficients at every tensor power. Vanishing of its positive quadratic form forces orthogonality to every matrix coefficient in the resulting self-adjoint algebra. This algebra separates points and contains constants, so its density proves injectivity. The same reasoning applies on a product of spatial links. Gauge projection commutes with the convolution by left and right invariance of the matching kernel. Constants and a nonconstant plaquette character are linearly independent invariants, since faithfulness gives $w(g)>0$ for $g\ne1$ and the other links of a plaquette can be fixed to identity. Positive invertible spatial half-weights preserve rank. The unmarked transfer has at least two positive eigenvalues, establishing the strict pressure inequality for $m>1$.

Each elementary plaquette belongs to one interval in either of its own directions. In either perpendicular direction it belongs to two intervals exactly when its base lies on a cut. This gives the factor $2^k$ with $k$ the number of perpendicular cuts, including periods of two cells. For the proposed exponential observable the fully replicated product therefore cancels the Boltzmann factor exactly. The numerator integrals equal one in both volumes, whence the corrected bound is attained and the uncorrected version fails. The example uses a closed-cell observable and every cell. It does not prove sharpness for an interior stress observable or a sparse choice of cells.

For the boundary alternative, conditioning on all tangential plane links leaves disjoint sets of interior links. Every plaquette touching a remaining link belongs to a unique closed cube. This assertion also holds along intersections of cuts, because a remaining link cannot lie in any perpendicular cut and hence can meet another cell only at a longitudinal endpoint. Conditional integration then factors as stated. The supremum over boundary conditions can be taken before either limiting operation, and may have no useful uniform bound under refinement.

## A pressure bound using two small unmarked cubes

For any symmetric partition function with positive transfer in each direction, use $s=2b$, $L=ms$, $m\ge2$. Write $p(\ell_1,\ldots,\ell_4)$ for $\log Z$ divided by volume, and $p_u=p(u,u,u,u)$. Let $1<r\le m$ with $rs$ even. Then
\[
 p_s-p_{rs}\ \le\ p_s-p_L\
          \le\left(\frac{r(m-1)}{m(r-1)}\right)^4(p_s-p_{rs}).
\]
Self-adjoint transfers with finite even traces suffice.

For a single varying period $u$ let $f(u)=\log\operatorname{Tr}T^u$ at even $u$. Using absolute eigenvalues, Hölder gives log-convexity of the trace at even lengths, and monotonicity of sequence norms gives monotonic decrease of $f(u)/u$. The latter applies to all transverse lengths, so $D(\ell)=p_s-p(\ell)$ is nonnegative for all the even side lengths used here, which are at least $s$. Convexity gives
\[
 f(ms)\ge \frac{m-1}{r-1} f(rs)
                -\frac{m-r}{r-1} f(s).
\]
Divide by $ms$ times the transverse volume and set $a=r(m-1)/(m(r-1))\ge1$. For any fixed transverse triple $u$ in the stated range,
\[
        D(ms,u)\le aD(rs,u)-(a-1)D(s,u)
                          \le a D(rs,u).
\]
Iterate over the four directions, with transverse lengths changing at each step. This gives the upper bound. Coordinatewise monotonicity gives the lower bound. The case $m=1$ has zero pressure difference.

In particular, with $r=2$ one may replace $Q_{b,L}(F)$ by the generally larger quantity
\[
       \exp\big\{16(1-1/m)^4 b^4(p_{2b}-p_{4b})\big\}
                           \langle F^{[2]}\rangle_{2b}^{1/16}.
\]
The cruder factor $16$ in the exponent also suffices. This comparison is at the original coupling and operator normalization. It uses only two unmarked and one marked integrals, at physical side lengths tending to $4h$ and $8h$. It involves no claim that a calibrated observable at another period has the same value. Taking a larger fixed integer $r$ reduces the uniform factor to $(r/(r-1))^4$ at a larger auxiliary period.

More generally the original marked period reduction can stop at any intermediate $2kb$ with integer $1\le k\le m$. Replace the power inequality by $(\operatorname{Tr} A^m)^{1/m}\le(\operatorname{Tr} A^k)^{1/k}$. No divisibility of $m$ by $k$ is necessary. The marked factor becomes the $1/(2k)^4$ root of the integral of $(2k)^4$ reflected copies. The pressure difference becomes $p_{2kb}-p_L$. The unnormalized rooted numerator decreases with $k$ at fixed $b$ and fixed coupling. The same local pressure comparison applies with an even base length and any larger even lengths in place of $rs,ms$, since the proof uses only their ratios.

## Sharpness for separate positive transfers

Fix $s$ and an integer $k\ge3$, and set $z=(k+\sqrt{k^2-4})/2>1$. For all positive integer lengths define
\[
 Z(\ell_1,\ldots,\ell_4)=
   \sum_{\varepsilon\in\{-1,1\}^4}
            z^{-\prod_{i=1}^4(\ell_i-\varepsilon_i s)} .
\]
This partition function is symmetric. In any fixed transfer direction $i$, pair the two signs of that coordinate. For the three transverse signs put $P=\prod_{j\ne i}(\ell_j-\varepsilon_j s)$, which may be negative. Their contribution is
\[
                    (z^{sP}+z^{-sP})(z^{-P})^{\ell_i}.
\]
The coefficient is a positive integer. In fact $a_n=z^n+z^{-n}$ obeys $a_0=2$, $a_1=k$ and $a_{n+1}=k a_n-a_{n-1}$. Use $a_{s|P|}$ copies of the positive eigenvalue $z^{-P}$. This supplies a finite positive diagonal transfer in every direction, independent of its time length, even below the base period. Its positive powers give the separate reflection-positive trace structure.

For $u\ge s$, the largest summand on the cube of side $u$ is $z^{-(u-s)^4}$. The sum lies between this value and sixteen times this value. Hence $p_u=-(1-s/u)^4\log z+O(u^{-4})$ with an absolute error at most $(\log16)/u^4$. At fixed $m,r$ the ratio $(p_s-p_{ms})/(p_s-p_{rs})$ tends to $[r(m-1)/(m(r-1))]^4$ as $k\to\infty$. Taking $m$ large next with $r=2$ proves sharpness of the uniform constant sixteen in this class. The example asserts separate positive transfers and no common local Wilson action.

## Independent control

I checked 33,888 periodic plaquette incidences with reflected cells, 64 exact separate transfer decompositions in the quadratic ring including transverse sizes below $s$, and ten numerical secant tests. The largest observed ratio at $r=2$ was $15.998295$. The limiting sharpness assertion uses the preceding analytic argument.

```python
"""Independent checks of the Wilson cube and pressure reduction."""
from collections import Counter
from itertools import product, combinations
from math import log, exp, sqrt


def faces(b,m):
    # Every direction uses site cuts. Variables on plaquettes are identified
    # by a canonical lower site and an unordered pair of axes.
    side = 2*b*m
    d = range(4)
    counts = Counter()
    for n in product(range(2*m),repeat=4):
        for i,j in combinations(d,2):
            for u in product(*(range(b+int(r not in (i,j))) for r in d)):
                x = tuple((b*n[r]+(b-u[r]-int(r in (i,j)) if n[r]%2 else u[r]))%side
                          for r in d)
                counts[x,i,j] += 1
    assert len(counts) == 6*side**4
    for (x,i,j),n in counts.items():
        assert n == 2**sum(x[r]%b==0 for r in d if r not in (i,j))
    assert sum(counts.values())>sum(1 for _ in counts)
    return len(counts)


def mult(k,n):
    a,b=2,k
    for _ in range(n):
        a,b=b,k*b-a
    return a


def prod(a):
    out=1
    for x in a:
        out*=x
    return out


def exact(s,k):
    # The trace of multiplication by z on its quadratic field is k.
    # Work in the exact ring Z[ζ]/(ζ²-kζ+1) with ζ=(k+sqrt(k²-4))/2.
    def mul(x,y):
        a,b=x
        c,d=y
        return a*c-b*d, a*d+b*c+k*b*d
    def powz(n):
        x=(0,1) if n>=0 else (k,-1)
        n=abs(n)
        y=(1,0)
        while n:
            if n&1:
                y=mul(y,x)
            x=mul(x,x)
            n>>=1
        return y
    total=0
    for lengths in ((2,3,s,s+1),(s,)*4,(s+2,2,s-1,s),(2*s,)*4):
        left=[powz(-prod(v-e*s for v,e in zip(lengths,eps)))
              for eps in product((-1,1),repeat=4)]
        raw=tuple(sum(z) for z in zip(*left))
        for i,t in enumerate(lengths):
            transverse=lengths[:i]+lengths[i+1:]
            right=[]
            for eps in product((-1,1),repeat=3):
                P=prod(v-e*s for v,e in zip(transverse,eps))
                multiplicity=mult(k,s*abs(P))
                assert isinstance(multiplicity,int) and multiplicity>0
                right.append(tuple(y*multiplicity for y in powz(-t*P)))
            assert raw==tuple(sum(z) for z in zip(*right))
            total+=1
    return total


def sharp(s,m,r):
    # At and above s the maximal exponent is always -(ℓ-s)^4.
    # For a large k use the log-sum-exp formula to test the secant factor.
    k=10**42
    logz=log((k+sqrt(k*k-4))/2)
    def p(l):
        e=[-prod(l-i*s for i in eps) for eps in product((-1,1),repeat=4)]
        M=max(e)
        assert M==-(l-s)**4
        return (M*logz+log(sum(exp((t-M)*logz) for t in e)))/l**4
    upper=(r*(m-1)/(m*(r-1)))**4
    ratio=(p(s)-p(m*s))/(p(s)-p(r*s))
    assert 0.996*upper<=ratio<=upper*(1+1e-10)
    return ratio


if __name__=="__main__":
    print(sum(faces(b,m) for b,m in ((2,1),(2,2),(3,1))),
          "periodic plaquette multiplicities passed")
    print(sum(exact(s,k) for s in (2,4) for k in (3,5)),
          "exact positive transfer decompositions passed")
    tests=[sharp(8,m,r) for m in (3,7,21,101,10**6) for r in (2,3)]
    assert max(tests)>15.99
    print("10 secant checks passed, largest ratio",round(max(tests),6))

```
