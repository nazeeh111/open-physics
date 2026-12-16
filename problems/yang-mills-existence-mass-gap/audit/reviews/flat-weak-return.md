# Shifted fillings and critical weak convolution

Verified Stack+ 85304dbbbb019bf8e4aa66d77178cffe7759348bd33f63d5a8c21020dc36fdfe against work/infrared-resume/flat-plan.md SHA-256 f73be82e3f3d529a76ce05bfc40482a6bf5d93f9bdf81cdb0629437fa8efb234. Sections 2 and 4 pass, including \(d=4,\ p=2\). Additional critical results are in work/trace-resume/flat-grid.md, Stack+ 0d3ecbc8f6a73309ae25016708a43a5912bad02aaec52d88a772491da7505e1e.

## Count and kernel

Immediately before each independent bit at scale v, lower bits give a uniform offset on a v-box. Condition on the earlier current-scale bits. Each panel swept by one side is a coordinate rectangle with widths at most v and t. For a prescribed plaquette to be on this panel the \(d-2\) normal offset coordinates are fixed, leaving at most \(v^2\) choices. The mass at each face is \(O(v^{2-d})\). The panel support enlarged by those offsets has volume \(O(t v^{d-1})\), also for the shorter sides. Averaging the final filling with side-shift parameter comparable to u gives the same estimates with \(v\asymp u\). The geometric exponent \(2-d+(d-1)/a\) is positive in the stated open range. The universal-lattice filling has diameter at most \(C_d H\), so the overlap on folding is bounded uniformly. This proves (1), with the case \(u=1\) given by the final panel alone. The norm relation \(1/a=1-1/(2p)\) lies strictly inside the allowed range at the critical exponent \(p=d/2\).

## Gradient and weak Young

When \(\partial_{u,i}\) reaches its own factor it becomes \(\partial_{2u,i}/2\). Commuting this past any remaining later factors creates \(2u\)-by-u rectangles, each a product of two u-squares up to transports. This justifies the bounded translated square list. The scalar averaging kernels applied in earlier stages are contractions in every counting norm. The total kernel in §4 therefore has scale contributions satisfying \(\|K'_u\|_a\le C u^{1-d+d/a}\). At criticality take \(a\) strictly between \(d/(d-1)\) and \((d-1)/(d-2)\). For \(d=4\) this is the nonempty interval \((4/3,3/2)\). At \(s=\lambda^{-1/(d-1)}\), summing below s in first norm and above in a-norm yields
\[
 C s/\lambda + C s^{a(1-d)+d}/\lambda^a
                        \le C\lambda^{-d/(d-1)}
\]
as a level count, valid when one set of scales is empty too.

For a direct weak Young proof let \(r=d/(d-1)\) and normalize the kernel weak r-norm to one. For any \(1<b<d\), writing \(b'=b/(b-1)>r\), the portions of the kernel above and below a threshold t have respectively first norm at most \(C t^{1-r}\) and \(b'\)-norm at most \(C_b t^{1-r/b'}\). The second piece convolved with f has sup norm at most \(\lambda/2\) when \(t=(\lambda/(2C_b\|f\|_b))^{1/(1-r/b')}\). For the first piece apply ordinary Young in b-norm and then Chebyshev. The weak output exponent is \(d b/(d-b)\). Interpolating at powers b on either side of \(d/2>1\) gives the required strong d-norm. This proof does not invoke a false strong r-norm bound on the summed kernel.

In the last variance estimate of §5, \(d=4,\ p=2\) permits \(p_0<2\) close to two and thus \(\alpha_0>0\). The final shell inequality \(\sum_l f_l^2\le(\sum_l f_l^p)^{2/p}\) is equality at this endpoint. In higher dimensions this particular last comparison is unavailable. The alternate nested-grid argument in flat-grid.md replaces variance tensorization by nearest-group projection at each scale and controls the cumulative quadratic error through a geometric convolution.

## Checks

Exact control work/trace-resume/flat_weak_check.py SHA-256 9e3e53a436b5c6d904275b22209bfcb11110a63ccb746f2b58c954f937b177a7 checks 36 panel counts in dimensions 2–5. It also verifies 8,152 distinct unit-face crossings in positive bit-path sorting and 47 edge-disjoint concentric cycles in the opposite-flux example. The latter checks concern the separate two-dimensional endpoint in flat-grid.md.
