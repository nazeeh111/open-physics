# Thermal matrix crossing on a fixed periodic box

I verified Stack+ packet 9aa037079f1996b806c7e2191cad161776e51106ff6977112b730d0c3b3996e4 and read tilted-continuation.md at SHA-256 174bce5059fcb05bd072f440b1f39f4a0da64cc350e2f8c9b76d3637d7aa4652. The two-direction crossing and matrix argument pass under the explicit finite-period assumptions. The argument does not establish a tilted transfer interpolation for the Wilson theory or a physical limit. I suggested stating the uniform bound on actual complex substrips with the real projected gaps bounded below, and choosing the interpolation anchor on each row away from an equal-time point.

With the original $A$ time zero the two projections of the moved insertion about the $B$ origin are $d+2h$ and $d+2k$. The other displaced projection is $P/2+d\pm v$ and the two stationary values are zero and $P/2$. The cyclic gaps remain at least $d/2$ in the required range since $d\le P/8$. Each anchored row or column therefore exists through the equal-time grid location by the diagonal hypothesis. Pairwise Cauchy estimates on smaller disks imply a common real extension even if the diagonal points were initially omitted, using a second grid point to approach them. Separate bounded extensions for all real rows follow by normal families with uniqueness on their real intervals. The Chebyshev estimates apply separately to obtain the maximum of the decaying indices. The major radius of the $3/2$ ellipse is $13/12$ and the available scaled disk has radius two. The minor radius of the $6/5$ ellipse is greater than $1/8$. The chosen diagonal restriction stays inside both smaller ellipses by a strict margin.

The two thermal expressions represent ordered words on either side, including the negative $z$ branch, where cyclic rotation combines the formal growing multiplier with the last heat gap. For a compact substrip all resulting gaps have positive real part. Use the spectral band trace bound $\operatorname{rank}Q_k\le e^{a(k+1)} Z(a)$ for arbitrarily small fixed $a>0$. Together with the fixed exterior heat factors this controls both exterior traces. For intermediate bands, the inverse gap commutator estimate and optimization of Gevrey order give decay strictly faster than the assumed growth on the matrix blocks. The $\epsilon$ growth on external energies may be kept uniformly below a fixed fraction of the heat padding. The factors depending on intermediate energy have real parts of the favorable sign on each branch. This justifies passing to the first integrated boundary commutator and testing it against the second ordered word. The trace identity for nonzero grid $v$ on either side extends by a one-variable identity theorem on the corresponding strip. At the second boundary the conjugated time test yields exactly $-D_h^\dagger$ because the real-time adjoint has the same real time and the two factors reverse order. The remaining trace is the negative of the Hilbert–Schmidt square with padding $P/4$ on both sides. This identifies the whole energy matrix since the positive heat multipliers have trivial kernel. This argument only uses one fixed thermal spectrum at a time.

For translated Gevrey tests the estimates are uniform over the compact translation range. The support condition on the pair ensures that every relative-time test still has the required support. Conjugating by the time translation of the second point and integrating gives the stated double commutation as a matrix identity. My assigned audit does not validate the later topological inverse argument.

The standard-library control below tests 120 rational matrix configurations including 119 nonzero squares, the failure of a same-order trace on a nilpotent commutator, and the ellipse constants.


```python
"""Exact rational tests of the cyclic thermal crossing form."""
from fractions import Fraction as F
from random import Random

def mul(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def comm(A,B):
    X,Y=mul(A,B),mul(B,A)
    return [[x-y for x,y in zip(a,b)] for a,b in zip(X,Y)]
def tr(A):
    return sum(row[i] for i,row in enumerate(A))
def T(A):
    return list(zip(*A))

rng=Random(21864)
count=0
for n in range(2,6):
    for q in range(30):
        def random_mat():
            return [[rng.randint(-2,2) for _ in range(n)] for _ in range(n)]
        A,B=random_mat(),random_mat()
        def smear(A):
            return [[F(x)*(2+(-1)**(i-j if i>=j else j-i)) for j,x in enumerate(row)]
                    for i,row in enumerate(A)]
        D=comm(smear(A),B)
        R=comm(smear(T(A)),T(B))
        assert R==[[-x for x in row] for row in T(D)]
        heat=[[F(int(i==j),2**(2*i)) for j in range(n)] for i in range(n)]
        value=tr(mul(mul(heat,R),mul(heat,D)))
        norm=sum(x*x*F(1,2**(2*(i+j))) for i,row in enumerate(D)
                 for j,x in enumerate(row))
        assert value==-norm
        if norm:
            count+=1
# Without the reversed order in the adjoint trace a nonzero upper
# triangular commutator can have vanishing square trace.
A=[[1,0],[0,0]]; B=[[0,1],[0,0]]
D=comm(A,B)
assert tr(mul(D,D))==0 and tr(mul(T(D),D))==1
assert F(6,5)**2<F(3,2)
assert (F(6,5)-F(5,6))/2>F(1,8)
print(count,'nonzero exact crossing squares, nilpotent control, ellipse constants')

```

## Positive inverse and graph limit on the logarithmic domain

I verified linked Stack+ packet c95e1da8b98269510922e488b0476b2c68a5740e7719aa67bd321cc6d60b432a with tilted-continuation.tex at SHA-256 5fcc76b6e254ba124a9caabfe3dbc4d3c71019f617aaeaac0331d1c0c9a87a30. Sections 4 and 5 of this version pass. The previous matrix audit covered the preliminary $E^{1/8}$ formulation. The present logarithmic rate still has $r(E)=o(\sqrt E)$ and is subadditive. Thus each fixed exponential seminorm incurred in the matrix comparison is absorbed by the Gevrey-2 spectral decay for mixed bands, with constants depending on the seminorm.

For the auxiliary cutoff, the radius $c d^{1+\alpha}$ stays in the selected branch and bounds the complex increment of $u$ by a small constant. The double exponential then has real part of its inner exponent bounded from below in the appropriate sense, namely $\operatorname{Re}\exp(u(z))\ge c'\exp(u(t))$. This gives a Cauchy cost $u^{pm}$ because $\alpha p=1+\alpha$. The optimizing $u$ is at most a fixed multiple of $\log(e+m)$. The derivative over the function is controlled by $u^p e^u$, hence by $C_K j\ell(j)^p$ on its stated superlevel set. On the complement the square-root inequality controls the cost after the crude spectral upper bound.

The normalized function $R$ satisfies $R(1)=1$, so the first cutoff telescopes correctly on $L\ge1$. For near bands the cutoff commutator uses the first derivative only over frequencies up to $M j\ell(j)^p$. At those frequencies the relative growth exponent times $\ell(|s|)^p$ is bounded by a multiple of $\ell(j)^{2p-2q}$, tending to zero. Outside, multiplication by $e^{Cj}$ is absorbed by taking $M$ fixed large and then $j$ large. For separated bands $m$ repeated inverse differences cost a ratio raised to $m$, with $\ell(m)/\ell(J)\to1$ at the stated choice. This gives arbitrary exponential decrease in $J$ because $2q-p>0$. The proof uses $1<p<q$ and does not give the endpoint $q=1$.

In the Galerkin estimate $[T,\chi_j]$ has the correct sign, the projection $F_n$ commutes with all cutoffs, and $E_j$ contains the supports of the seven neighboring terms. Taking the large-index supremum is legitimate first with only finitely many nonzero terms, and the remaining indices use only the original norm bound before the limit. The $m+1$ estimate controls the summation in the target $m$ seminorm. Weak convergence in the Hilbert space and truncation of each spectral weight identify a limit in every seminorm domain. Testing against bounded-energy vectors gives the actual inverse there, without assuming self-adjointness of the original unbounded pair.

Finally the graph argument applies the averaging to both components with $U_{-t}$. This produces a pair on the original graph by continuity in the common domain. Uniform integrated square norm and strong continuity on the fixed weak test vector give the same weak limit as the unshifted pair. Graph closure and the defining adjoint identity then give the resolvent at the actual closure of $A$. The norm identity upgrades weak convergence for the graph pair, and taking the two parameters independently passes all commutations through the weak limits, including both adjoints. The partial isometry of the bounded transform is unchanged on its support. The exact controls below give 420 Galerkin identities, 346 failures on a reversed commutator sign and five exponent checks.


```python
"""Galerkin recurrence with a noncommuting spectral compression."""
from fractions import Fraction as F
from random import Random

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mv(A,x): return [dot(row,x) for row in A]
def diag(f,x): return [a*b for a,b in zip(f,x)]
def add(a,b): return [x+y for x,y in zip(a,b)]
def sub(a,b): return [x-y for x,y in zip(a,b)]
rng=Random(1008)
good=wrong=0
for n in range(2,9):
    for j in range(30):
        A=[[F(rng.randint(-6,6),5) for _ in range(n)] for _ in range(n)]
        T=[[int(a==b)+dot(a,b) for b in A] for a in A]
        chi=[[F(rng.randint(0,6),6) for _ in range(n)]]
        chi.append([1-c for c in chi[0]])
        # Equation on the first n-1 coordinates only.
        u=[rng.randint(-9,9) for _ in range(n-1)]+[0]
        v=mv(T,u)
        v[-1]+=10
        for f in chi:
            z=diag(f,u)
            lhs=dot(z,mv(T,z))
            term=dot(z,diag(f,v))
            remainder=0
            for g in chi:
                x=diag(g,u)
                remainder+=dot(z,sub(mv(T,diag(f,x)),diag(f,mv(T,x))))
            assert lhs==term+remainder
            if lhs!=term-remainder: wrong+=1
            good+=1
for q in [F(1001,1000),F(9,8),F(5,4),F(2),F(10)]:
    p=(1+q)/2
    assert 1<p<q
    assert 2*p-2*q<0 and 2*q-p>0
    # At the boundary p=q, the near-band absorption argument
    # has no vanishing logarithmic coefficient to dominate constants.
    assert 2*q-2*q==0
print(good,'Galerkin identities,',wrong,'wrong-sign failures, 5 endpoint tests')

```
