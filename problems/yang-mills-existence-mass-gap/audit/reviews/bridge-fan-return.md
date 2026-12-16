# Dyadic fans and counting coarse defects

I verified Stack+ packet 276a74c0490e4bc8a69beafe2f4a7c32ea165e138e2a60e378fb01c85321b7cb with three ancestors in work/wilson-resume. The section on the improved dyadic area exponent in bridge-statistical-plan.md, SHA-256 a47a3602c27271c5a09d6468314e97bc11d9145d6e4a05859280f0ffded1192e, passes. I also checked a stronger summation for the exclusions in its transported interpolation. I assume the frame rounding theorem and do not review it here.

## Window separation and supports

Let a square be spanned by axes \(i,k\) and write \(j\) for the remaining spatial axis. For \(h=\lceil\sqrt r\rceil\), a uniformly chosen transverse path first moves \(a\) steps along \(j\), then \(r\) along \(k\), then \(-a\) along \(j\), where \(0\le a<h\). Each path uses distinct edges and has length at most \(3r\). Its squared mean edge multiplicity, summed over the edges, is
\[
 \frac rh+\frac{2}{h^2}\sum_{\ell=1}^{h-1}\ell^2
  =\frac rh+\frac{(h-1)(2h-1)}{3h}\le C\sqrt r .
\]
In particular the two outside legs cannot be treated as disjoint across offsets. The polar estimator needs only the length bound for individual paths and pays the square of the sum of the absolute weighted influences on each edge, giving the displayed cost. The marked interval of width \(r\) along \(i\) then has total variance proxy \(C r^{3/2}/\beta\). For the two other terms use convexity of \(\exp(c\sum |X_p|^2)\) on the entire vector of matrix differences with one common \(a\) for all marks. Each term for that fixed offset uses the \(j\)-normal window of width \(a\) and a straight path of length \(r\), at either endpoint of the \(i\)-strip. It costs \(C ar/\beta\) and vanishes for \(a=0\). The three estimates combine by Hölder.

One can color each coordinate circle by greedily excluding distinct sites at circular distance at most \(r+1,r,h\), respectively, for \(i,k,j\). The product has at most \(C r^2 h\) colors. Within each color the intervals along \(i\) are identical or separated by an unused step, and the same holds for the \(j\)-intervals in the two other comparisons separately. At any shared normal window the transverse edge sets are disjoint across marks by the other coordinates, including on arbitrarily many distinct time slices. Thus each auxiliary orientation chain is active on just its chosen window, with constant projection outside, and all such coordinates may use one joint gauge projection. The supremum of the auxiliary power kernel at polynomial cost in the width follows from the Haar ball estimate and contraction of the supremum. The total log cost of the corresponding Schatten factors per mark is \(O(r\log(2r)/H)\). This uses the original spatial-periodic law. No claim for a conditionally weighted system enters the inference.

## Rates on repeated misses

For a fixed violation type at \(j\) prescribed time slices the aggregate violation has cost \(\exp(-c jD/r^3)\) with the proposed coloring. For the count violation the most numerous color gives at least \(\lceil c j m_r/r^3\rceil\) witnesses. At each witness the rate \(c\beta\tau^2/r^{3/2}\) dominates \(O(\log\beta)\), including the cost of all subset choices from at most \(jD\) candidates. At \(r\ge2\) the factor \(m_r/r^3\) is at least \(cD/(\beta^4\log\beta)\) and the witness rate at least \(c\beta^{1/4}/\log^2\beta\). At \(r=1\) the rate is stronger. A common violation on a fraction \(c/\log\beta\) of the slices therefore costs at least \(c nD/\beta^4\) in the negative logarithm, even with the color, scale and slice choices. The resulting trace norm and bridge deductions are those of bridge-center-killing-return.md. Notably the trace roots are taken with all spatial regulators fixed.

## Allowing exceptional offsets

A stronger count uses the joint measure on starting sites and offsets in the proposed interpolation. All estimates below concern the same aligned dyadic interpolation. For a fixed starting site \(x\) and offset \(\alpha\), the tested \(r\)-squares in the discrepancy and covariance arguments lie within distance \(C r\) of \(x\) and have origins congruent to \(\alpha\) modulo \(r\). This follows from the geometric sum of previous parent distances. Include all these squares and their dyadic subdivision trees. Use a lift of \(x\) to the integers, with the offset relabeled under period changes, and keep the whole local calculation in that lift. Every pair with no large square or lift exception in these trees admits the original projected-to-lifted estimates.

Fix one violating \(u\)-square with a specified orientation. In a period cell enlarged by \(Cq\) the square has only a bounded number of lifts. At scale \(r\ge u\) it can be a dyadic descendant of at most \((r/u)^2\) containing squares per lift by varying the planar offsets. Each such ancestor permits \(O(r^3)\) starting sites with \((q/r)^3\) possible offsets in the chosen cell. Thus the total count divided by \(q^3\), summed over the larger dyadic scales, is at most \(C(q/u)^2\). In particular any elementary lift violation, including a face dual to the exceptional graph, costs \(Cq^2\) in this normalized count. Summing over all violations costs at most
\[
 C q^2 H(1+m_1)^{2/3}
    + C\sum_{u\le q} (q/u)^2 m_u.
\]
If this is \(O(D/\beta)\), replace the entire Gaussian at \(x\) by independent standard noise only when more than half its offsets have been excluded. The number of these sites is \(O(D/\beta)\) by Markov's inequality. At every other site the good half of the offsets gives the same covariance lower bound up to a factor two, since distinct offsets use independent terminal seeds there. In an edge discrepancy the sets of seeds remain independent between distinct offsets in one common lift. Hence each excluded offset costs a bounded second moment times \(q^{-3}\), while for the surviving offsets the original positive majorant recursion applies. The bound for this recursion was over all offsets and sites with no conditioning, so restricting the left side loses nothing. Whiten the surviving sites as before.

For example set \(\tau_1=\epsilon,\ m_1=D\beta^{-3}\), and for \(u\ge2\) take
\[
 \tau_u=\epsilon (u/q)^{1/4},\qquad
 m_u=D\beta^{-1}(u/q)^{5/2}.
\]
Then \(\sum_u\tau_u=O(\epsilon)\), as needed to compare transports, and the exception cost is \(O(D/\beta)\). Each product of four half-size holonomies is in the covering chart once \(\epsilon\) is small. The projected defect at the new scale supplies the new bound, irrespective of relative threshold sizes. The refined coloring above yields for a count violation at \(u\ge2\) the per-slice rate
\[
 c\beta \tau_u^2 m_u/u^4
         \ge c' D\beta^{-2}(q/u).
\]
The per-witness rate is now bounded below by \(c\beta^{1/4}\) and absorbs the entropy uniformly. At \(u=1\) the count rate is \(cD\beta^{-2}\), and the aggregate rates exceed the corresponding requirements at all scales. Pigeonhole using weight 1 at the first scale and \(u/q\) above it. Their sum is bounded, so the repeated-miss rate is at least \(c n D\beta^{-2}\). This suffices for the proposed comparison from length \(C\beta^3\), since the crude bridge endpoint estimates use \(C'\beta D\). These refinements preserve the exponentially volume-dependent character of the result.

## Finite incidence check

The independent control work/trace-resume/bridge_fan_check.py, SHA-256 7f31e22c136b3b8829e3a644a02cf616107ac5f745d1d93ce856876761461326, tests 64,091 paths, 22,632 fan costs, 945 dyadic offset counts and 7,227 rate comparisons. It detects 22,463 omissions of the shared legs in the cost and 780 period wrap cases with the wrong offset residue. These are incidence and arithmetic controls. They do not test the probabilistic estimates or the frame theorem.
