# Center-sector lower comparison in discrete time

I verified root Stack+ packet 31f0a9e63cea83cab9551607aae9c8d6a7f109a62897ae90207897a12e50e6b6 against work/channel14/center-levels.md SHA-256 08f96be83ef474fc56b420222b6e16895774b6a2b44c6c6f576b06443991a9f2. The new lower bound passes, including fixed endpoints and the two shortest circumferences. I checked the plateau and spectral-weight conclusions conditional on the stated mark and cut bounds.

## The slab used by the lower bound

For $G=\mathrm{SU}(q)$ take the faithful realification of the defining representation with normalized inner product. The chord is the same as the normalized complex Frobenius chord. The group is simply connected. Take $H\ge C\sqrt\beta$, with $C\ge4$ large enough for Theorem 1.2 of Gauge estimates on open slabs of Wilson lattices with a short circle, work/dynamics-resume/seam-slab.tex SHA-256 ea056f7020d66dc8de4897c2cdadf5d35d65d8b98631fbb8bced22fc8f7d8679. Its operator bound (1.8) has no temporal margins. For $m=\lfloor\sqrt\beta\rfloor$, with both endpoint spatial layers included, one compact-coordinate mark r and $a=1/\beta$, the cost threshold is $C m M/\beta$ and the failed operator norm is $\exp(-c m M/\beta)$ or smaller. This is at most $1/2$ for sufficiently large $\beta$ uniformly in $H\ge C\sqrt\beta$ and every $R\ge1$. This estimate is at the actual normalized projected transfer and uses only the auxiliary increasing time period inside the slab theorem. The geometric input is independent of the tilt used in the upper bound.

Let the seam variables be the positive short links based at r at all columns and all times $0,\ldots,m$. Choose the Borel gauge on layer r of the slab from its tangential array alone by the first countable choice within additive error $mM/\beta$ of the minimum. This is defined on every array and does not depend on any seam variable, even if the mixed gate fails. It need not be equivariant. The event can still use the gauge-invariant minimum and the mixed plaquette costs as in the slab theorem.

## Conditional change of variables

For a central $z=\exp(2\pi i j/q)$ one may take a diagonal traceless skew logarithm with $j$ entries $2\pi i(j/q-1)$ and $q-j$ entries $2\pi i j/q$. Write $D_t=\exp(tL/m)$. It has operator norm one and $|D_{t+1}-D_t|\le C_q/m$. Left multiplication at a seam link by $h(x,t)D_t h(x,t)^{-1}$ is fixed after conditioning on the non-seam links. At fixed external arrays the factors at time zero and m are I and $zI$. The map is therefore a bijection from the internal variables in the first path integral onto those with the translated final endpoint. Inversion uses the same tangential data and the inverse factors. Product Haar is preserved conditionally, and Fubini gives the full change without differentiation of h. The internal integral includes the time links unchanged. Their role in the conditional gauge choice causes no difficulty.

Index a mixed face by its tangential link from a to b, write $T$ for that link and $T'$ for its translate at the other end of the compact step. The original matrix difference has norm $|T U_b-U_aT'|$. With $C_a=h_aD_{t(a)}h_a^{-1}$ and $C_b$ defined in the same way, the transformed difference is
\[
       C_a(TU_b-U_aT')+(TC_b-C_aT)U_b.
\]
Put $W=h_a^{-1}T h_b$. The second norm is
\[
 |W D_{t(b)}-D_{t(a)} W|
      \le 2|W-I|+(C_q/m)\mathbf1_{\{\text{time step}\}}.
\]
This uses no property of $T'$. At $R=1$ the same tangential link in both slots is treated correctly. At $R=2$ the other compact base has a distinct positive link, and no short link based at r occurs in its mixed faces. All other plaquettes are unchanged. The endpoint spatial factors are invariant under the global center. There are exactly $mM$ temporal mixed faces based on this seam, so the total log density loss on a good input is at most
\[
         C\beta\big(mM/\beta+M/m\big)\le C' M\sqrt\beta .
\]
The factors $1/2$ on the endpoint magnetic action can only reduce an upper bound on the increment by the sum of new nonnegative costs. The image of the good event need not be good. The unweighted line normalization and ground division are identical for the two kernels.

## Character comparison

The resulting inequality $P^m(x,z y)\ge aW_g(x,y)$ holds for every z with one common $a=\exp(-C M\sqrt\beta)$. Replacing y by $z^{-1}y$ and averaging gives $P^m\ge aW_g A_c$ pointwise, where $A_c$ is averaging on the terminal argument. There is no extra factor of the order of the center. For any unit f transforming by a nontrivial character, $A_c f=0$ and $A_c |f|=|f|$. The remainder has a nonnegative kernel, so
\[
 \langle f,P^m f\rangle\le
 (1-a)\langle|f|,P^m |f|\rangle+
        a\langle|f|,W_{\rm bad}|f|\rangle
       \le 1-a/2 .
\]
Positivity as an operator is needed for P, not for the remainder. It follows that every positive normalized eigenvalue in such a sector has energy at least $-\log(1-a/2)/m\ge a/(2m)$, with the polynomial prefactor absorbed by increasing C. This is a bound on center sectors. It does not provide a lower bound for the full neutral spectrum.

## Observable weight and local support

For the upper statement the disks can be chosen first using a fixed desired error and the finite q, then the mark and good-fraction thresholds and finally the size constants. The expected fraction of columns outside the selected disk equals the single-column probability by translation invariance if the selected center is a function of the mean. On the large-component event the nearest center of the mean agrees with that of the component for sufficiently small disk radius and missed fraction. Thus $\phi_0^a$ differs in ground second norm from the smooth character plateau by $O_q(\delta+\sqrt\gamma+\sqrt{p_{\rm bad}})$. For a plateau with transfer deficit $\epsilon$ at power n, the spectral mass above lattice energy u is at most $\epsilon/(1-\exp(-nu))$. Choosing u exponentially small with slack in its exponent makes this negligible. The plateau is in the nontrivial character and the exact ground component vanishes. The same holds for $\phi_0^a$, whose phase agrees with the plateau. This gives the claimed low spectral weight without assuming translation invariance of the one-column observable itself.

At fixed sufficiently large $\beta$ and fixed R, state the limiting atom for every subsequential weak limit in $x=\exp(-E)\in[0,1]$ as $H\to\infty$ on allowed transverse sizes. Compactness gives such limits for these uniformly bounded positive measures. Each closed interval $[1-\varepsilon,1]$ inherits the lower mass by the closed-set bound under weak convergence. Intersect them to get an atom at 1. For a fixed $\beta$ the constants need enforce only one sufficiently small error. Arbitrary precision may require increasing $\beta/R^8$ and $H/R^2$. These statements do not imply uniqueness of the entire measure under the large-volume limit.

A stronger support criterion for invisibility is available. For any gauge-invariant observation depending on a subset of links in a spatial slice, suppose every cycle of its support graph has winding in the short direction divisible by q. The cochain assigning $1$ to each positive seam link and zero elsewhere restricts to an exact $\mathbb Z/q$ cochain on that graph, by integrating from a root of each component and using the cycle condition. Hence the center action on those links is implemented by a vertex gauge, with arbitrary continuation to other vertices. The observable is fixed by the center. This includes every contractible support and every support missing a parallel seam. Its product with the finite-volume ground has exactly zero projection into nontrivial center sectors, also after any bounded spectral multiplier of P. A selected-phase limit and its local observable algebra still need their own construction.

The exact work/dynamics-resume/center_levels_check.py SHA-256 15e30613ec73b9a2bedaf69832e152d379820ac6cd14791f8770f3bb35633840 tests 15,625 quaternion comparisons with coincident tangential connectors, including 1,125 zero-gauge-error equalities and 4,330 genuine cost increases. It checks 663 finite character contractions and 120 finite support cochains, with 16 winding obstructions and 104 exact restrictions. These are finite controls of the change of variables and symmetry, without a continuum extrapolation.
