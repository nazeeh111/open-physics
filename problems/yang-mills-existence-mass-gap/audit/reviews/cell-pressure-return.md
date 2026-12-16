# Review of the two-shape pressure bound

The workspace-root Stack+ packet **edb57801d7a52efcaf865ea8801f3ea5814a333c234f2c120d9a8303021bec35** verified without stale items. The reviewed source has SHA-256 **c6fc79bb54f087312b953c95273af537ed65c92ed75eacbd92a9167a29ce7b27**. I checked its definitions against the surrounding Wilson cell manuscript.

**Decision.** The pressure elimination and the resulting sufficient condition pass. The upper bound compares three integrals for each original pair of mesh and period at unchanged coupling. It still requires an estimate along a sequence of such pairs in the prescribed order. It does not assert smallness at the selected phase from three numerical values at one mesh.

Let \(s=2b\), \(L=ms\), \(t=qs\) and \(2\le q\le m\). Every varied period is even and at least four. With the other triple \(\ell\) fixed, write \(v=\prod_i\ell_i\) and \(f(r)=rvp(r,\ell)=\log\sum_j|\lambda_j|^r\). The even traces exist from the compact transfer kernel. Hölder gives
\[
  (L-s)f(t)\le(L-t)f(s)+(t-s)f(L).
\]
The endpoint \(t=L\) is immediate. Division by \(Lv(t-s)\) yields a lower bound on \(p(L,\ell)\) with coefficients \(t(L-s)/(L(t-s))=\alpha\) and \(-s(L-t)/(L(t-s))=1-\alpha\) on \(p(t,\ell)\) and \(p(s,\ell)\), respectively. Monotonicity of sequence norms says exactly that \(f(r)/r\) is nonincreasing, including when the logarithm is negative. This step requires no divisibility of \(m\) by \(q\).

Each application replaces one \(L\) by \(t\) on the positive branch. The subtracted branch in step \(j+1\), \(0\le j<4\), has one \(s\), \(j\) lengths \(t\) and \(3-j\) lengths \(L\). Its pressure is therefore bounded above by \(p(s,t,t,t)\) by separate monotonicity and symmetry. Its nonpositive coefficient is \(-\alpha^j(\alpha-1)\). Summing these four coefficients gives \(1-\alpha^4\) with the correct direction for a lower bound. The volume ratios are \(q^{-3}\) for the rectangle and \(q^{-4}\) for the cube. Thus the two exponents in the manuscript follow by multiplying by \(-s^4\). For \(q=2\), increasing \(\alpha\) to 2 lowers the pressure bound since \(p_t\le p(s,t,t,t)\), and it gives the exponents \(15/8\) and \(-1\). Adding any uniform action constant per site cancels because \(1+(15/8)2^3-2^4=0\). For the inverse purity identity \(T^s\) is positive even if only self-adjointness of \(T\) is used, because \(s\) is even.

The marked integral is nonnegative and the unmarked denominators strictly positive. The sixteenth root commutes with either lower limit on the extended nonnegative reals. Thus the factor \((2h_P)^{64}\) becomes \((2h_P)^4\) and \(2^{-384}\) becomes \(2^{-24}\). Since \(h_P=P/(4m)\to h>0\), eventually \(m\ge2\). The two physical periods are \(as=4h_P\) and \(2as=8h_P\). Neither the smaller tori nor their couplings are recalibrated independently. In particular this sufficient criterion needs no interchange of the two lower limits and no comparison of differing continuum free energies.

## Equality and failure controls

For the pressure argument restricted to lengths at least \(s\) take a fixed integer \(k\ge2\) and
\[
         Z_{r_1,r_2,r_3,r_4}=k^{-\prod_i(r_i-s)}.
\]
For fixed other triple put \(D=\prod_i(\ell_i-s)\). The partition function at length \(r\) is the trace of the \(r\)th power of the scalar operator \(k^{-D}\) on dimension \(k^{sD}\). Its pressure is \(-\log k\prod_i(1-s/r_i)\), symmetric and nonincreasing in every argument. The rectangle pressure is zero, and \(p_L=\alpha^4 p_t\). Consequently the proposed lower bound is exact in this class at every \(m,q\), and replacing the fourth power by the third fails whenever \(q<m\). At \(q=2\) the ratio coefficient \(\alpha^4-1\) approaches 15 with increasing \(m\). This tests precisely the separate convexity and monotonicity information used on the interval \([s,L]\). The construction has no claim to be a Wilson law or to represent all lengths below \(s\).

The independent script **cell_pressure_check.py**, SHA-256 **49cf2ec6f7cdd12433f21288241f72b25971917e8be2c22ffcce67ca15e9ab6a**, passed 3,675 exact period triples, including nondivisors, the endpoint \(m=q\), coefficient cancellation and the equality example.
