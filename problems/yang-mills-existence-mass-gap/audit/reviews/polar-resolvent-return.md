# Independent audit of commutation by positive regularization

Stack+ packet **104ae2a15d608ab42b28d025cf661dbe267037087d5171ccf8bf521651dec662** verified current at review. The manuscript note SHA-256 is **f87296f6d94b93bfd6f77950be757be8d71fc92fd8b92bea93abb11eb0c4c957**. The argument passes for commutation of the algebras of the indicated closed operators. It gives no essential self-adjointness assertion for a single smeared field. The distinction between the minimal closure and the maximal adjoint is necessary.

## Inverse and domain

On the common smooth energy domain, iterated commutator bounds with a fixed power of $L$ imply continuity in all graph seminorms by expanding $L^k A$. The translated pairs are differentiable there and graph integration of the regularization is legitimate. The two-sided band estimate for $\mathrm{ad}_L^j B$ costs $R^{2p}$ because each term is paired as two time derivatives of translated fields. No estimate with $p$ increasing with $j$ would suffice for the far-band argument as written.

On a fixed interval with the bump positive, the regularized form bounds the time-averaged squared norm, with constants allowed to depend on the fixed positive regularizer. Differentiation of the average part transfers to $f'$ by parts. The point derivative estimate uses Taylor remainder at order $k-1$ for the differentiated function. The inner averaging step costs $R^{3/8}$ since a first derivative of a rescaled one-dimensional kernel has $L^2$ norm of order $\delta^{-3/2}$. The error costs $R^{p-(k-1)/4}$, bounded for the specified $k$. The first commutator therefore has relative form bound $O(R^{1/2})$. Translations in the Fourier representation preserve the band. Gronwall up to times $\sqrt R$ and rapid Fourier tails beyond those times give the stated small commutator with the cutoff.

The compressed operator in the Galerkin equation is bounded on each bounded spectral subspace, which lies in every graph domain. That subspace need not be finite dimensional. Its lower bound one gives the unique solution there. In the identity for $X_j^2$, the first term uses $\chi_j^2 u_m$ in the range of $F_m$. The near bands lie in the same upper interval through $16\cdot 2^j$. For the far bands the disjoint cutoffs remove the product term and the iterated inverse difference estimate applies to the remaining block. Multiplying by $2^{jk}$, the total neighboring factor is at most $7\cdot 2^{3k} C 2^{-j/2}$, below one half past a fixed start for each $k$. The next weighted supremum gives a summable upper bound on $\|L^k u_m\|$. A single weak cluster point belongs to all domains by lower semicontinuity of the bounded truncations of these norms. Against a bounded-energy test vector the projected equation becomes the exact weak equation for all sufficiently large $m$. Symmetry on the smooth domain and density imply $Bu=v$. The closed graph lower bound implies closed range for the closure, and the range contains the dense smooth domain. The everywhere-defined inverse is symmetric and bounded and hence self-adjoint. The original domain is preserved by this inverse.

## Order of limits and adjoints

Write $A_0=\bar A$ for the closure from the stipulated smooth domain. For $u_*=(1+A_0^*A_0)^{-1}v$ the quadratic functional without the regularizer differs from its minimum by $\|x-u_*\|^2+\|A_0(x-u_*)\|^2$ on the graph domain. The regularized minimizer lies in the smooth domain for $v$ there. Dropping only its own nonnegative regularization term gives the printed bound. One must take the upper limit at each fixed smooth competitor before sending the competitor to $u_*$ in graph norm. The smooth domain is a graph core by the definition of $A_0$. This proves strong convergence both for the inverse and the field times the inverse, uniformly bounded by one. The argument does not need $u_*$ to have finite regularization integral.

On the smooth domain, commutation with a bijective map there commutes through its inverse. This applies to all cross-support factors, their formal adjoints and the integrated squares. The bounded extension of $A R_\varepsilon$ has adjoint restricting on that domain to $R_\varepsilon A^\sharp$. Pairing on the dense smooth domain suffices for this identity, with no claim of equality with any unbounded composition on its full domain. Bounded cross commutation, including both adjoints, now holds at independent positive regularizations. Strong limits give weak limits for the adjoints. Multiplication by a fixed bounded operator is separately weakly continuous, so one limit at a time is sufficient. Products of two arbitrary weakly convergent nets would be inadequate. Finally the resolvent is injective and the Borel inverse of $t\mapsto 1/(1+t^2)$ on its nonzero range recovers the absolute-value projections. The strictly positive multiplier $t/(1+t^2)$ on $t>0$ preserves the support of the polar partial isometry. Both algebras commute.

## Smeared currents

For the Wightman stress hypotheses of the detector manuscript take $L=1+H$. At fixed physical test support, time derivatives of any order act on the smearing and leave the point-form spectral growth exponent unchanged. Decomposition in unit energy bands, with integrations by parts on separated bands, gives the bound by $\|L^p \xi\|$ for the same integer $p$ after rounding the point exponent up. Graph convergence of arbitrary order follows by choosing the number of integrations by parts larger for each output seminorm. The closures from the word and smooth energy domains agree by spectral cutoff and joint temperedness, as in the detector manuscript. A compactly supported pair strictly spacelike apart remains spacelike for sufficiently small independent real time shifts. All four field and conjugate-field commutations on words extend by smooth-domain continuity and word density in that topology. Thus the construction applies to the bounded polar data of these smeared currents. It does not prove affiliation of arbitrary additional fields lacking the same bounds or a Yang–Mills spectral gap.

## Discriminating graph-core example

On $\ell^2(\mathbb N_0)$ put $L e_n=(n+1)e_n$ and
$(A z)_n=(n+1)^2 z_{n+1}+n^2 z_{n-1}$ with negative indices omitted. Define $A=A^\sharp$ on rapidly decreasing vectors. All commutators with $L$ have the same order-two bound, since each shift changes energy by one. Define $x_0=1,x_1=0,y_0=0,y_1=1$ and extend both by $z_{n+1}=-n^2 z_{n-1}/(n+1)^2$ for $n\ge1$. Induction gives $|x_{2k}|,|y_{2k+1}|\le1/(k+1)$ with opposite parities zero. Testing against rapidly decreasing vectors by summation gives $A^*x=0$, $A^*y=e_0$. Hence $x$ cannot belong to $\operatorname{Dom}(\bar A)$, since otherwise $0=\langle\bar A x,y\rangle=\langle x,A^*y\rangle=1$. The resolvent of $1+\bar A A^*$ fixes $x$, while the resolvent of $1+A^*\bar A$ in the argument cannot fix it. Taking two independent tensor factors and the sum of their generators gives cross commutation at every time while preserving this individual obstruction. This distinguishes the limiting product and illustrates the scope of the conclusion.

The exact check below verifies the discrete Wronskian, recursions and summability bounds on an initial segment. The induction and formal adjoint argument above cover the full example.

```python
"""A non-essentially-self-adjoint control for the choice of graph closure."""
from fractions import Fraction as F


def vectors(n):
    x=[F(1),F(0)]
    y=[F(0),F(1)]
    for k in range(1,n):
        for a in [x,y]:
            a.append(-F(k*k,(k+1)**2)*a[k-1])
    return x,y


x,y=vectors(180)
for k in range(90):
    assert abs(x[2*k])<=F(1,k+1)
    assert abs(y[2*k+1])<=F(1,k+1)
    assert x[2*k+1]==y[2*k]==0
for n in range(180):
    assert (n+1)**2*(x[n]*y[n+1]-x[n+1]*y[n])==1
for n in range(1,180):
    for a in [x,y]:
        assert (n+1)**2*a[n+1]+n**2*a[n-1]==0
print("180 exact discrete Wronskians, two formal adjoint equations, and square-summability bounds pass.")

```
