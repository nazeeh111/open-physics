# Bounding a hidden rotation at a complex singularity

A complex rotation can become large without changing a single squared distance. The following argument controls this possibility for the complexification of a planar motion. The conclusion is local. It allows meromorphic poles of the squared distances, which the [holomorphic case](holomorphic.md) did not treat.

## 1. A quantitative estimate allowing a common acceleration factor

Use the [two complex coordinates and cut notation](force-cuts.md), now with a distinguished origin $z_0=w_0=0$. The positions need not be centered for the estimate. For nonempty $D\subseteq\{1,\ldots,N\}$, allowing the full set, let
$$
 \begin{aligned}
 d_z^0(D)&=\min_{i\in D,\ j\in\{0,\ldots,N\}\setminus D}|z_{ij}|,\\
 F_z^\lambda(D)&=\sum_{\substack{i\in D,\, j\notin D\\ j\ne0}}
                           U_{ij}/z_{ij}-\lambda\sum_{i\in D}m_i w_i
 \end{aligned}
$$
for any $\lambda\in\mathbb C$. Define the other formula by interchanging $z,w$. Set
$$
 T=\sum_{i<j}|U_{ij}|,\qquad B=\sum_i m_i|z_iw_i|,\qquad
 H=T+|\lambda|B ,
$$
where sums refer only to actual bodies.

**Theorem.** For generic positive masses there are $c>0$ and $K<\infty$ such that, whenever $H\sqrt B>K$,
$$
     \max_D \max\{d_z^0(D)|F_z^\lambda(D)|,\
                      d_w^0(D)|F_w^\lambda(D)|\}\ge c H .           \tag{1}
$$
The constants can be chosen uniformly on compact sets outside a proper homogeneous real algebraic set in the positive masses. Here we make no assertion of genericity on every mass hyperplane.

To prove it, suppose there were sequences with $H\sqrt B\to\infty$ and left side divided by $H$ tending to zero. Allow positive masses tending to specified positive limits. Use semialgebraic curve selection on the coordinates and the two quantities $1/(H\sqrt B)$ and the normalized left side as in the cut proof. The stronger expression with the origin has a minor technical issue if an individual $z_i$ or $w_i$ vanishes. We may perturb each member of the sequence by an arbitrarily small amount to avoid all such zeros. All quantities are continuous on the open set of nonzero ordinary pair differences and $B>0$, after continuously choosing the original local square roots. No lower bound on an individual $z_i$ or $w_i$ is needed. We can also arrange $\lambda\ne0$.

For algebraically independent limiting masses use a separate valuation coordinate for **every** mass, ordered from 1 to $N$. As before prepend time order and denote the resulting valuation by $v$. On adjoining the auxiliary edges
$$
                      U_{i0}=U_{0i}=-\lambda m_i z_i w_i
$$
let $\gamma$ be the maximum of $-v(U_e)$ and $\gamma_0$ its first coordinate. Thus $\operatorname{ord} H=-\gamma_0$, using real absolute values along the arc. With $\beta=\operatorname{ord}B$ and $\kappa=\operatorname{ord}\lambda$,
$$
          2\gamma_0>\beta,\qquad
          \kappa+\beta\ge-\gamma_0,\qquad
          3\gamma_0+\kappa>0.                                     \tag{2}
$$
These use only the divergence of $H\sqrt B$ and $H\ge|\lambda|B$.

The depth balances (4) of the cut proof hold on the enlarged graph. For a cut containing the origin sum from its complement instead. The denominators change sign, and both the minimum gap and the absolute value of the test stay the same. An auxiliary edge contributes exactly the added term in $F_z^\lambda$ or $F_w^\lambda$. The argument with subclasses therefore applies with no other change.

For a selected edge, put $a_{ij}=v(z_{ij}),\ b_{ij}=v(w_{ij})$ and $d_i=v(m_i)$. Its depth sum is
$$
          a_{ij}+b_{ij}=
    \begin{cases}
        2\gamma+2d_i+2d_j,& i,j\ne0,\\
        -\gamma-v(\lambda)-d_i,&j=0 .
    \end{cases}
$$
In a simple cycle the alternating sums of these depths vanish. By (2) the ordinary and auxiliary time-coordinate sums are distinct. Therefore there are equally many positive and negative steps of each kind. In particular the entire term $-\gamma-v(\lambda)$ cancels, including its mass coordinates. Each auxiliary label $i0$ can occur just once, contributing an odd number in the mass coordinate of $i$ while all ordinary contributions are even. Thus no auxiliary edge occurs. The ordinary-edge argument of the cut proof, now taking the least label of the cycle, excludes the rest. This is the parity argument of [Liu and Liu, Lemma 4](https://arxiv.org/html/2612.21783v1) with (2) supplying the needed distinction in time orders.

The set of positive limits of the failing sequences is semialgebraic by projection and closure, misses every algebraically independent list and thus has empty interior. It is invariant under $m_i\mapsto h m_i,\ \lambda\mapsto h\lambda$ for fixed $h>0$, since $H$ and the forces multiply by $h^2$ and $B$ by $h$. Its Zariski closure gives the proper homogeneous exceptional set, and a subsequence argument gives uniform constants on compact subsets of the complement.

A mass exception is essential. For example take $z=w=(R-1,R,R+1)$, $\lambda=0$, $m=(1,1/4,1)$ and signed lengths $1,1,-2$ in the order $12,23,13$. The cut forces are all zero, $H=1$ and $B=9R^2/4+2$ tends to infinity with $R$.

## 2. The angular rate can have at most a simple pole

For this section and Section 3 all inertial coordinates are measured from the center of mass. Suppose a real planar Newtonian solution of constant positive centered inertia admits continuation along a complex path to a sector about a finite time, written $t=0$. Assume each squared distance is meromorphic at zero, or even that all are meromorphic after a common substitution $t=u^l$ with $l$ a positive integer. There is no single-valued hypothesis on the positions. For masses as in (1) the following holds.

**Theorem.** In a frame along a chosen edge, the angular rate of the frame in physical time is $O(|t|^{-1})$. In inertial planar coordinates the continued functions have the form
$$
       z_i^{\rm in}=t^\alpha Z_i,\qquad
       w_i^{\rm in}=t^{-\alpha} W_i                                 \tag{3}
$$
for one complex number $\alpha$ and functions $Z_i,W_i$ meromorphic on a common finite cover. The statement permits algebraic branching of the distance functions and a complex power in the positions. In particular an exponential of a pole cannot be hidden by such a rotation.

To see this, take the frame with one axis along a chosen edge, dividing by its continued signed length. The Gram reconstruction of Section 2 of the holomorphic proof uses only algebraic operations and square roots, so its coordinates $X_i,Y_i$ and the signed lengths are meromorphic after a further finite power substitution. Write $z_i=X_i+\mathrm iY_i,\ w_i=X_i-\mathrm iY_i$ for these frame lists. The physical inertial lists on the sector have the form $e^f z_i,e^{-f} w_i$ where $f'=\mathrm i\omega$ and $\omega$ is the angular rate. The angular momentum identity of that proof gives a meromorphic $f'$ on the finite cover. The signs of the continued lengths are the original dynamical choices. We need no global continuation around the event.

If $f'$ has order $-h<-1$ in $t$, set $\lambda=-(f')^2$. For every nonzero frame germ $w_i$,
$$
 e^f(e^{-f}w_i)'' =
       w_i''-2 f' w_i'+((f')^2-f'')w_i
       =-\lambda w_i+o(|\lambda|\,|w_i|).
$$
Here $w_i'/w_i=O(1/t)$ and $w_i''/w_i=O(1/t^2)$ by its convergent fractional Laurent series. Zero germs contribute exactly zero. Interchanging the lists changes the sign of $f$ and preserves the same estimate. By the acceleration equations, on each cut $F_z^\lambda$ is the negative sum of the corresponding acceleration remainders with mass weights. Since $d_z^0(D)\le|z_i|$ for $i\in D$, the left side of (1) is $o(|\lambda|B)$. But $B\ge|\sum m_i z_i w_i|=I>0$ and $|\lambda|\to\infty$, contradicting (1). This proves the bound. Integrating the remaining Laurent series gives $f=\alpha\log t$ plus a function holomorphic on the cover. Absorb its exponential in the two lists to obtain (3).

## 3. A restriction on the possible complex power

One can exclude all algebraic exponents except the resonances of the two time derivatives if the positive masses are algebraically independent over $\mathbb Q$. Equivalently the argument applies when $N-1$ mass ratios are algebraically independent, by multiplying all masses by one positive scalar and rescaling time to realize independence of all $N$ masses. More generally the following statement holds.

**Proposition.** In (3), let the masses be algebraically independent over $\mathbb Q(\alpha)$. For at least one label with nonzero frame coordinates, the leading exponent of $t^\alpha Z_i$ or $t^{-\alpha}W_i$ is 0 or 1. In particular $\alpha$ is rational. If the masses are algebraically independent over $\mathbb Q$ alone, any irrational or nonreal $\alpha$ therefore has to be algebraic over the field of the masses.

Each leading exponent of $Z_i,W_i$ is rational. For a nonzero body both its inertial germs are nonzero as functions. Indeed an identity in one coordinate continues back to the real motion where the other coordinate is its conjugate. At most one body can be identically at the origin.

Suppose every nonzero leading coefficient survives two time derivatives. In the $z$-denominator cut equations the acceleration term for a nonzero body now has the form
$$
 t^\alpha (t^{-\alpha}W_i)''=
               t^{-2} W_i \big((b_i-\alpha)(b_i-\alpha-1)+o(1)\big),
         \qquad b_i=\operatorname{ord}_t W_i .
$$
The $w$-denominator equations use $a_i+\alpha$ for $a_i=\operatorname{ord}_t Z_i$. These parenthesized leading constants are valuation units because the mass valuation can be taken trivial on $\mathbb Q(\alpha)$. Use one new auxiliary edge for each nonzero body, with weight $m_i Z_i W_i/t^2$ multiplied by the indicated coefficient in its respective column, including the higher terms. Ordinary edges have the same weights in both columns. Thus the selected edges and their depths agree for purposes of the two columns, although the nonzero residues of an auxiliary weight may differ. If a body is identically zero, use it as the origin vertex, allowing parallel auxiliary and ordinary edges. The subclass balance for the origin follows by complement, since the non-origin body equations hold. The ordinary edge between a nonzero body and the origin body retains its original two mass factors.

Now $\gamma_0\ge2$ by the nonzero inertia. The two kinds of time sums are $2\gamma_0$ and $2-\gamma_0$, which are distinct. Each vertex of the depth graph still has degree at least two by its column's balance. The parity and cycle proof in Section 1 works unchanged. This contradiction proves the assertion about the leading exponents. The last implication follows since an $\alpha$ transcendental over the mass field would preserve algebraic independence of all masses over $\mathbb Q(\alpha)$.

The resonance alternative is a genuine limit of this argument. A constant or linear term in an inertial coordinate is killed by differentiation twice. Its contribution can then disappear in one column only, invalidating the inference about the common selected edge set.
