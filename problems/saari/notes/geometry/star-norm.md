# A sign test on the three inner masses

This is the exact interpolation argument for equation (2) of [the shrinking-triangle proof](star-fast.md). It proves a strict inequality over an entire continuous mass domain. It does not sample possible orbits.

Let $D_i>0$, $s_i=D_j+D_k$, $g_i=D_i s_i^2$ on cyclic indices $1,2,3$, and $H=D_1 D_2+D_2 D_3+D_3 D_1$. Take complex numbers $z_i$ with $\sum z_i=0,\ |z_i|^2=s_i$ and $\operatorname{Re}(z_i\bar z_j)=-D_k$ for distinct indices. Choose the orientation so $z_i\bar z_j=-D_k-i\sqrt H$ for cyclic $i,j,k$. Up to nonzero common scalars, the masses and inverse cubes are
$$
           m_i=g_i^{-1/3},\qquad a_i=z_i^3/g_i ,
$$
because the product $w_i$ of the other two masses has cube proportional to $g_i$. The centered Laplacian on the two-dimensional label space has trace and determinant
$$
       T=\sum_i(M-m_i)a_i,\qquad M B=M\sum_k m_k a_{k+1}a_{k+2},
       \qquad M=\sum m_i .
$$
For example the determinant follows by summing its three principal minors on the full label space. It suffices to show that the following real scalar is nonzero for pairwise distinct $D_i$:
$$
                        F=\operatorname{Im}(T^2\bar B)/\sqrt H .
$$
This avoids division by a possibly vanishing determinant.

## Removing the radicals

Every product $a_i\bar a_j$ is $(z_i\bar z_j)^3/(g_i g_j)$, with diagonal numerator $s_i^3$. Use the formal square root $I^2=-H$. After multiplying two such products and taking the coefficient of $I$, $F$ is a rational-coefficient cubic in the three mass variables with coefficients rational in the $D_i$. Form $N$ as the product over the nine independent cube-root choices for the first two masses, leaving the third fixed. This is invariant under changing the third root too, by homogeneity of degree three. In particular $N$ is rational and vanishes whenever $F=0$.

For a direct calculation put $p=g_1g_2g_3$. Replace $a_i\bar a_j$ by $p^2a_i\bar a_j$ and $m_i$ by $p^{1/3}m_i$ with cube $p/g_i$. This scales $F$ by $p^5$ and its norm by $p^{45}$. The cubic norm over a variable $u$ with $u^3=U$ is
$$
        \prod_{\omega^3=1}(A+B\omega u+C\omega^2u^2)
                  = A^3+UB^3+U^2 C^3-3UABC .
$$
The [script](check_star_norm.py) applies this first to the first mass, then the second. After the first step the exponent of the third mass is minus the exponent of the second modulo three.

## A degree bound before interpolation

The polynomial used is
$$
      P=N\prod_i D_i^{27}s_i^{42}
       =p^{45}N\bigg/\prod_i D_i^{18}s_i^{48}.
$$
To check polynomiality, expand a term of $T^2\bar B$. Fix an index $i$. Among its four inverse-cube factors there are at most three occurrences at that index. For $n$ such occurrences there are at most $3-n$ mass factors at that same index, since each of the two trace summands and the determinant summand has its mass index different from its inverse cube indices. The exponent cost in $D_i$ is at most $n+(3-n)/3\le3$. For $n\le2$ the cost in $s_i$ is at most $2n+2(3-n)/3\le14/3$. For $n=3$ a conjugate pair occurs and gives the factor $s_i^3$, so the cost is only three. These statements hold for either conjugate coefficient. Terms in the full norm that survive have exponents of the masses divisible by three. Hence the indicated powers suffice. Under common scaling of all $D_i$, the $m_i$ have degree $-1$, the $a_i$ degree $-3/2$, and $F$ degree $-10$. Thus $P$ has degree $3(27+42)-90=117$ and is homogeneous.

## Positive coefficients after splitting two intervals

Relabel so $D_1>D_2>D_3$ and scale $D_3=1$. Set $u=D_1-D_2$, $v=D_2-D_3$. Recover the polynomial $P(1+u+v,1+v,1)$ in $u,v$ by evaluating on $\{0,\ldots,117\}^2$ with integer arithmetic. Newton forward differences recover each coefficient exactly. The degree bound in each variable proves uniqueness. There are 5385 nonzero coefficients.

For each homogeneous part of degree $j$ in $u,v$:

* If $v\ge u>0$, factor out $u^j$ and substitute $v/u=1+t$ with $t\ge0$. The resulting coefficients are nonnegative and the degree-25 part has strictly positive constant coefficient.
* If $u\ge v>0$, factor out $v^j$ and substitute $u/v=1+t$. Write the coefficients as $a_{j,l}$ for the monomial $v^j t^l$. Only $a_{24,1},a_{25,1},a_{26,1}$ are negative. For each such $j$ the three terms
$$
      v^{j-1}\big(a_{j-1,2} t^2+a_{j,1} t v+a_{j+1,0} v^2\big)
$$
are strictly positive together, since $a_{j-1,2}>0$ and $4a_{j-1,2}a_{j+1,0}>a_{j,1}^2$. The three groups use distinct monomials.

Run `python3 -B check_star_norm.py` for the grid, integer divisions, coefficient counts and exact sign tests. Thus $P>0$ for $D_1>D_2>D_3$. The sign reverses under an odd permutation in the cyclic orientation used here. Relabeling, with conjugation if needed, preserves nonvanishing, so $P\ne0$ for any three distinct $D_i$. In particular the trace-squared to determinant ratio required by the dynamics cannot be real there.
