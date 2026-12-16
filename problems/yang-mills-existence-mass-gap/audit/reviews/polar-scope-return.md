# Independent review of regularized squares and energy-bounded VOAs

The Stack+ packet **104ae2a15d608ab42b28d025cf661dbe267037087d5171ccf8bf521651dec662** verified. The SHA-256 of regularized-squares.md was **f87296f6d94b93bfd6f77950be757be8d71fc92fd8b92bea93abb11eb0c4c957**.

**Decision.** The abstract implication passes with all translated commutations and a common finite exponent for each operator's sequence of iterated commutators. It applies to simple unitary vertex operator algebras already satisfying polynomial energy bounds. I find no corresponding derivation of those bounds for all simple unitary VOAs in the packet. The result concerns strong commutation of the closed operators through their polar algebras. Essential self-adjointness of a formal symmetric operator would require a further hypothesis.

## Check of the operator estimates

The fixed commutator order implies $\|L^k A\xi\|\le C_k\|L^{k+p}\xi\|$ by the binomial commutator expansion, so conjugation is smooth in the graph topology on the given domain. On a band of radius $cR$ the product form for $A^\sharp A$ costs $O(R^{2p})$ even after any fixed number of commutations, by putting the differentiated factors on opposite sides of the scalar product. The integrated term and its derivatives are legitimate in that topology. The differentiation of the integrated conjugate of the square uses integration by parts against the bump. The weighted Hölder estimate loses $R^{2p\theta}$ since the residual norm is bounded by $b$. For the point term take $k>4p+1$ and $\delta=c_0R^{-1/4}$ with the support inside the strictly positive part of the bump. The derivative averaging kernel has $L^2$ norm of order $\delta^{-3/2}$. The Taylor remainder is $O(R^{p-(k-1)/4})\|\xi\|$, and $R^{3/8}\le R^{1/2}$. The resulting first commutator bound is on the whole band, including non-eigenvectors and their conjugates.

On that same band the differential inequality for the form norm along $\exp(itL/R)$ has coefficient $C/\sqrt R$. Fourier parameters through $\sqrt R$ give a uniformly bounded Gronwall factor. For the rest the ordinary operator bound times the Schwartz tail gives the needed gain. For separated spectral bands the inverse Sylvester map has the stated reciprocal-gap norm, by its integral on the band pair. Choosing the number of commutations after the desired decay exponent avoids any need for analytic bounds on the constants $C_j$.

The Galerkin compression is bounded and invertible on each spectral subspace, even if that subspace is infinite dimensional. The smooth cutoff preserves the range of the compression. Thus the dyadic form identity follows by testing the compressed equation with $\chi_j^2 u_m$. For distant bands the only remaining term pairs $\chi_j^2 u_m$ with $B\chi_l u_m$, so division by $b(\chi_j u_m)$ is controlled. In the near sum, multiplying by $2^{jk}$ costs at most $2^{3k}$ on each of seven neighboring terms. At large $j$ this is absorbed by $2^{-j/2}$, and only the fixed initial range remains. The uniform estimates at $k+1$ imply the graph bounds at $k$ by summation. Weak passage against bounded-energy vectors gives a solution inside the full smooth domain. Lower boundedness makes the range of the closure closed, and the solution on a dense range makes the inverse everywhere defined and symmetric.

The inverse and $A$ times the inverse are contractions preserving the smooth domain, as are their adjoints restricted to that domain. The cross commutations then follow there by bijectivity and extend by boundedness. Minimization gives convergence of the regularized inverses in the graph norm of $\bar A$ on dense input vectors. The limit of the corresponding bounded operators is strong on all inputs. For adjoints, weak convergence suffices by passing each regularization parameter separately. The function $t\mapsto(1+t^2)^{-1}$ recovers the positive spectral variable by Borel inversion and its operator has no kernel. The partial isometry of $\bar A(1+\bar A^*\bar A)^{-1}$ is that of $\bar A$ because $t/(1+t^2)$ vanishes only at zero. No step identifies the closure of a formal adjoint with a maximal adjoint.

## Specialization and literature

Use [Carpi, Kawahigashi, Longo and Weiner, Sections 5–6](https://arxiv.org/pdf/1503.01260#page=49), with the shifted modes and Fourier coefficients of (105)–(106). On the Hilbert completion put $L=1+L_0$. The smooth domain is their $\mathcal H^\infty$, invariant under each smear. Their field is the closure from the finite-energy space $V$. A vector in $\mathcal H^\infty$ is approximated in every graph seminorm by its finite-energy truncations. The polynomial mode bound (107), summed against a smooth Fourier sequence, gives the same closure from $\mathcal H^\infty$. In each iterated commutator only the Fourier multiplier $(-n)^j$ is added by $[L_0,a_n]=-n a_n$, keeping the energy order fixed. This mode identity also proves smooth-domain invariance directly.

For homogeneous $a$ of weight $d$, the formal adjoint on this domain is the finite sum
\[
   (-1)^d\sum_{\ell\ge0}\frac{1}{\ell!}
              Y(L_1^\ell\theta a,\overline f),
\]
by [the relation preceding (94)](https://arxiv.org/pdf/1503.01260#page=38). The finite sum terminates by the positive grading. It preserves the test support, and one takes the maximum of the finitely many energy orders. Passage from $V$ to $\mathcal H^\infty$ uses the same graph bounds. Formula (111) rotates all supports. For two smooth tests supported in disjoint open intervals there is room for small independent rotations of their compact supports. Equation (120) then gives every required cross commutation including those of the formal adjoints. The polar-algebra conclusion is precisely the locality condition for (114) and Definition 6.7. The construction of the associated net then uses their Theorem 6.8. The constants and energy exponents may vary between fields.

[Henriques and Tener, Integrable VOAs, Theorems 5.10 and 5.11](https://arxiv.org/pdf/2612.14770#page=49), version 1 dated 9 December 2026, prove polynomial energy bounds from AQFT-locality and list equivalent conditions including integrability and strong locality. Their list does not include polynomial energy bounds alone. Combining the packet's converse with those theorems under the common unitary VOA conventions would add that equivalent condition. This does not establish the full CKLW Conjecture 8.18 for a VOA lacking such bounds. [Carpi, Tanimoto and Weiner](https://arxiv.org/abs/2103.16475) use local energy bounds derived at a particular energy order and have a [correction](https://doi.org/10.1007/s00220-023-04791-w) concerning the Hermitian hypothesis.

I also checked [OpenAI, Strongly rational unitary vertex operator algebras and conformal nets](https://github.com/openai/math/blob/main/preprints/Strongly-rational-unitary-vertex-operator-algebras-and-conformal-nets-September-25-2026/paper.pdf), PDF Git blob **b636cf43e5ccc8f7981599b45fd2ba1e365d9eb8**. Theorem 3.1 and Corollary 3.4 address simple unitary strongly rational VOAs. Section 3.5 uses the $C_2$ degree saving in (3.25) to improve the order of the polynomial estimate. The [formal scope note](https://github.com/openai/math/blob/main/lean/docs/280.md) limits formal coverage to the initial construction clause. This reading does not independently rerun the external Lean formalization. I did not find an earlier general argument from arbitrary polynomial order in the sources checked. This is a literature assessment, not a priority claim.

## A counterexample to dropping translated commutation

On $\ell^2(\mathbb N_0)$ use $L e_n=(n+1)e_n$ and
\[
                  A e_n=(n+1)^2 e_{n+1}+n^2 e_{n-1}
\]
with the lower term omitted at zero. Use the full rapid-decay domain for $A=A^\sharp$. All iterated commutators have energy order two because the two shifts change $L$ by one in absolute value. Finite sequences are a graph core for the closure by the order-two bound.

Set $u_0=1$, $u_1=i$, and $(n+1)^2 u_{n+1}+n^2 u_{n-1}=i u_n$ for $n\ge1$. For $M_n=\max_{k\le n}(k+1)|u_k|$, one has
\[
 M_{n+1}\le (1+2/(n+1)^2)M_n
\]
because $n(n+2)/(n+1)^2\le1$. Hence $M_n$ stays bounded, $u\in\ell^2$, and the core calculation gives $A^*u=iu$. Thus the closure of $A$ is symmetric with a nonzero deficiency vector. Taking $C=A$ gives all cross commutations at the single time zero. If the strong conclusion held here, the polar algebra would be abelian and $\bar A$ normal, forcing self-adjointness by symmetry. In fact $[A_t,A]e_0=-2i\sin(t)e_0$, so the translated commutation hypothesis fails exactly where required.

For a separate control on the scope, take two independent tensor copies $A\otimes1$ and $1\otimes A$ on the joint smooth domain of $1+N_1+N_2$. They satisfy all translated commutations. Neither is essentially self-adjoint, by the same defect vector tensored with a basis vector. Their polar algebras do commute. This verifies the distinction in the packet.

The checks below evaluate the real recurrence after writing $u_n=i^n v_n$. All 160 rational steps and 32 phase commutator tests passed.

```python
"""Jacobi deficiency and translated commutator checks in exact arithmetic."""
from fractions import Fraction as F

v = [F(1), F(1)]
bound = F(2)
for n in range(1,161):
    v.append((v[n]+n*n*v[n-1])/(n+1)**2)
    assert (n+1)**2*v[n+1]-n*n*v[n-1] == v[n]
    assert F(n*(n+2),(n+1)**2) <= 1
    assert F(n+2,(n+1)**3) <= F(2,(n+1)**2)
    bound *= 1 + F(2,(n+1)**2)
    assert (n+2)*abs(v[n+1]) <= bound < 8
print("160 exact Jacobi defect steps and the square-summability majorant passed")


def apply(z, x):
    # z is a Gaussian integer of norm one, representing exp(i t).
    y = [0j]*(len(x)+1)
    for n,c in enumerate(x):
        y[n+1] += z*(n+1)**2*c
        if n:
            y[n-1] += z.conjugate()*n*n*c
    return y


for z in [1+0j,1j,-1+0j,-1j]:
    for n in range(8):
        x = [0j]*n+[1+0j]
        xy = apply(z,apply(1+0j,x))
        yx = apply(1+0j,apply(z,x))
        ans = [a-b for a,b in zip(xy,yx)]
        expected = [0j]*(n+3)
        expected[n] = (z.conjugate()-z)*((n+1)**4-n**4)
        assert ans == expected
print("32 phase commutators passed, including the nonzero translated obstruction")

```

## Manuscript revision

The successor packet **23308a9f2260b7c822de7d27cf5188436c485d53876b24015762f44efa94e34a**, manuscript SHA-256 **23f2186eabc162b73726db84e94da5896bc37b3599068d5aeabdbb6f41dcd42c**, passes the requested Sections 5–7 check. It also replaces the earlier common-commutator-order hypothesis by the weaker adjoint-pair condition. The new average places all differentiation on the smooth time bump. The graph pairs with simultaneous $U_{-t}$ on both entries lie in the original graph and have the same weak limit by the contraction budget. Testing the limiting equation on the original graph core identifies the adjoint of the closed operator. The norm budget and lower semicontinuity then give strong convergence of the pair. This avoids relying on a common order for the successive commutators of the unregularized field.

The Wightman band proof uses $|i-j|-1$ only for separated bands, so the weighted block Schur test is summable. A smooth energy cutoff acts on a joint word test by multiplication in its common time frequency. Its Schwartz convergence suffices after a fixed left field and establishes equality of closures. Translation and adjoint stability give the net locality conclusion. Global cyclicity needs the stated subfamily density.

I checked [CKLW v4, Definition 6.7 and Theorem 6.8](https://arxiv.org/pdf/1503.01260v4#page=53). The definition of strong locality applies to an energy-bounded unitary VOA without a simplicity qualifier. Simplicity enters their irreducible conformal net theorem. The revised theorem has the correct scope. The shifted modes, their commutator sign, formal adjoint coefficients, graph cores and relation to Henriques–Tener are consistent with the sources checked in the original review. The revised Jacobi coefficients give $A^*x=0$, $A^*y=e_0$ by cancellation of adjacent terms, and $\langle e_0,[A_t,A]e_0\rangle=-8i\sin t$. The two by two example has an unsmoothed null direction on every block, while for each fixed positive averaging width the regularized inverse norm tends to zero along the blocks. Thus the strong convergence result cannot be promoted to norm convergence under the revised assumptions.
