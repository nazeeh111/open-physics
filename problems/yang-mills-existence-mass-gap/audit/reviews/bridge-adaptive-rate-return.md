# Adaptive rate and entrance bounds

I verified Stack+ packet 144c8da2a6ea124fb5788927404042490bb5911ded7b3ea8a1f4a3ffe8329d78 with four ancestors in work/wilson-resume. The joint rate and entrance sections of bridge-adaptive.md SHA-256 00f6116a8ddbf7c0076f77fa04a8114d7cfb86316d23ddc343fff8d4297cfb36 pass, conditional on the deterministic frame comparison there. I also checked the use of the earlier adaptive gauge estimates in the rate argument.

## Good evaluations at all thresholds

Take the one-color estimate at scale \(u\), with at most \(C u^{5/2}\) colors as in bridge-fan-return.md. Over a list of \(k\) slices the logarithmic moment of the sum at coefficient \(c\beta/u^4\) is at most \(C kD/u^{5/2}\), by equal-exponent Hölder over the colors. For simultaneous violations the first term of the proposed threshold pays this normalization, using \(\beta a\ge1\) and sufficiently large \(C_0\). The second term gives rate at least
\[
       c k\beta D a\,u^{-2}(u/q)^{1/2}
          \ge c k\beta D a^2(q/u)^{3/2},
\]
since \(a q^2\le1\). In the count test at \(u\ge2\) take \(\lceil ck m_u/u^{5/2}\rceil\) witnesses of a single color. The number of choices from at most \(kD\) candidates has log cost per witness bounded by \(C+\log(C D u^{5/2}/m_u)=O(\log\beta)\). The exponential gain per witness is at least \(c\beta/u^{3/2}\ge c\beta^{1/4}\). This gives the same rate as for sums. At \(u=1\) count excess gives \(c k\beta Da^2\), since the per-witness entropy is at most \(C+\log(C/a^2)\). Counts can be real even below one, because of the ceiling and the strict excess.

The total weight obtained with 1 for elementary count types and \(u/q\) for other types is bounded. A union bound over types, selected colors and subsets of the \(n\) times gives the rate \(c n\beta Da^2\) after changing constants, since \(\beta Da^2\ge D/\beta\gg\log\beta\) in the proposed range of \(H\). The single-time and all-slice trace deductions use \(n\to\infty\) at fixed regulators as in bridge-center-killing-return.md. In particular the orthogonal compression to misses has norm at most \(\exp(-c\beta Da^2)\).

## Normalization and level induction

With \(h=z^{-D+H^3-1}\), the one-step row \(L^2\) norm is bounded by \(\sqrt h\exp(CD)\), combining the uniform kernel upper estimate with the row mass bound. Consequently the upper bound is \(h\exp(CD)\) on all positive powers and \(\|\psi\|_\infty\le\sqrt h\exp(CD)\). At two good endpoints the Haar gauge balls and the alignment estimate give \(h\exp(-C\beta Da)\) on one step. For every power at least two the two outer kernels may end on good fields. The middle operator, including the identity at power zero, has quadratic form on their indicator at least
\[
   \left(\int_{\mathrm{good}}\psi\right)^2
          \ge (4\|\psi\|_\infty^2)^{-1}.
\]
This restores exactly one factor of \(h\), with constants absorbed since \(\beta a\ge1\). The same calculation with unrestricted one-step lower bounds gives \(h\exp(-C\beta D)\) for arbitrary endpoints.

For levels in decreasing geometric order with ratio \(b\ge8\), choose \(L_a=\lceil C_2/a\rceil\). At length \(m\ge L_a/2\), a miss throughout the \(m-1\) interior sites costs at most \(h\exp(CD-c(m-2)\beta Da^2)\) before dividing by the bridge density. The denominator between endpoints good at \(ba\) is at least \(h\exp(-C\beta Dba)\). Thus for \(C_2\) large, the ratio is bounded by \(\exp(-c'\beta Da)\). For the first level bounded below by \(a_0/b\) enlarge \(C_2\) once to handle the unrestricted denominator. Since \(L_a\ge4L_{ba}\), the two first hits from the opposite ends in the shorter intervals leave at least \(L_a/2\) interior steps, and prior miss restrictions are outside the retained segment. No nesting of good sets is required. Polynomial accumulation of the factor two across all levels is absorbed by \(D\). Keep the final length large enough for two disjoint end intervals and a nonempty middle, as in bridge-block.tex. The comparison via the two first-hit factors retains \(h\) at every length, including the limit against \(\psi(x)\psi(y)\), so \(h\) cancels in the quotient. The comparison to the unprojected power at length \(C\beta\) costs \(\exp(CD)\), and \(\beta H^2 L\le CD\) for \(H\ge\beta^2\).

## Smaller spatial threshold for transfer alone

If using (B) of the adaptive plan, retain the graph length in the form \(C(H+Da^{4/3})\). In (A) this adds \(CHs^2\) to the squared bound, so every \(s^{-1}\|Y_s\|_2\) in (B) gets an additional \(C\sqrt H\). After summing and cubing in the squared estimate, this costs \(CH\log^3(2q)\). This fits \(CDa\) for all levels at \(H\ge C\sqrt\beta(\log(2\beta))^{3/2}\). In the simply connected case \(H\ge C\sqrt\beta\) already suffices. This argument uses the optimized thresholds in (B), without restricting to the example schedule following (C).

The independent control work/trace-resume/bridge_adaptive_rate_check.py SHA-256 6076cf97751da630a28524b2f907e66740a2a3ae4dc5584f125877e0f9f0cce6 checks 2,553 squared rate comparisons, 258 rounded level lengths and 774 normalization cancellations. These are arithmetic controls only.
