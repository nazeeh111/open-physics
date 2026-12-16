# Harmonic endpoint control by fractional feedback

I verified Stack+ packet 9c001a2b1217a8a9d2f6226eac183b656572e8cf353176bfa96033e494da46a1 at work/trace-resume/replica-harmonic.md SHA-256 e50c585daeb62b11208efbeb37499069304c1d7c30608f953b96154a17733232. Sections 1 and 2 pass with the indicated perimeter, initial gauge and transfer inputs. The assumed gauge estimate follows from the extended version of work/dynamics-resume/harmonic-replica.md below.

## Initial gauge

Fix $p\ge6$, $H\ge C_p\beta^{p/4}$, $n\le\beta^{1/2}$ dyadic and $q$ the largest dyadic integer at most $\sqrt{\beta n}$. Write $b_*=\beta^{-1/2}$ and take the initial assumptions of Section 1. The Borel gauge of the companion article Long spatial transports and harmonic interchange for Wilson transfer kernels can be chosen with
\[
 \|a_0\|_p\le C_pb_*,\qquad
 \|P_s-I\|_3+\left\|\sum_{i=0}^{s-1}\tau^i a_0\right\|_2
      \le C_p b_*\sqrt{s}\,w_s,\qquad
 w_s=\min\{s^{1/8},(n/s)^{1/8},\sqrt{\log(2n)}\},
\]
using normalized spatial counting, in each coordinate direction, for all dyadic $1\le s\le n$. Here $P_s$ denotes the ordered straight product in that same gauge. The following are the changes from the earlier sixth-moment version.

The correction graph in the simply connected cover has length $C H(1+D\beta^{-3p/4})^{2/3}\le C D\beta^{-p/2}$. The descendant argument gives lifted dyadic squares in $L^p$ at scale $C_pb_*\sqrt s$ since the sum of $(s/u)^2 (b_*\sqrt u)^p$ is dominated by the largest dyadic $u\le s$. For arbitrary initial rectangles up to $n$, the fraction of chart exceptions is at most $C s^2\beta^{-2}\log(2s)+C s^2\beta^{-p/2}$ by the fourth moment assumptions and recursive bisection. This is at most $C (b_*\sqrt s)^3$ even for $s=\beta^{1/2}$, giving the lifted third norm. The matching of the two parent schedules for a straight link and the connector sorting in harmonic-replica.md therefore hold in $L^3$ by Minkowski and Jensen for the squared average. Their constants are summable dyadically.

Take the terminal angle thresholds $\eta_u=c u^{-1/16}$. For $u\le q\le\beta^{3/4}$ we have $b_*\sqrt u\;u^{1/8}\le\beta^{-1/32}$. The $L^3$ norm of a terminal support indicator inflated by the corresponding spatial scale is thus bounded by
\[
 C_p(b_*\sqrt u/\eta_u)^{p/3}\le C_p b_*\sqrt u .
\]
Indeed the squared local average of the lifted square at a nearby site is bounded by the average over a box of a fixed larger multiple of the side. Markov and the $p$ norm give the stated support bound. With the factor $\min(1,s/u)$ from a displacement or terminal discrepancy, the sum of these costs is $C_p b_*\sqrt s$. The unit $L^p$ estimate uses $\sum b_*u^{-1/2}/\eta_u\le C b_*$. Markov and $\sum_{s\ {\rm dyadic}}w_s^{-3}\le C$ give a single realization of the coisometries at the promised costs. All vertical oscillation and positive-height maximal estimates in the three-dimensional lift use only exponents strictly above one. For the long increments use exponent three. The comparison layer may have radius merely comparable to $s$. Binary decomposition gives the resulting product bound also for shorter prefixes with the same right hand side.

For the additive conversion use
\[
  P_s-I-\sum_{j=0}^{s-1}a_j
   =\sum_{j=0}^{s-1}(P_j-I)(\exp a_j-I)
     +\sum_{j=0}^{s-1}(\exp a_j-I-a_j),
\]
where here $a_j$ enumerates successive spatial logarithms. By Hölder with exponents three and six the second norm of the right side is at most $C s b_*^2 \sqrt s\, w_s$. This fits the claim since $s b_*\le1$. This proves (2) also for the larger range. If higher moments are wanted, take the initial square and chart assumptions with index $2p$ and arbitrary rectangular tests at order $p$ for $p\ge6$, $H\ge C_p\beta^{p/2}$. The same reasoning gives $L^p$ for products and $L^{p/2}$ for straight sums. The rectangle exception count now uses a summable geometric series at order $p$.

## Window costs

For a fixed test and $k$ prescribed intervals one may first greedily choose at least $k/(Cs)$ starts separated in circular time by $4s+4$, then use the product spatial coloring with at most $Cs^3$ classes of size $\le C D/s^3$ per retained time. Distinct intervals having a common type have distinct starts. Arbitrarily large auxiliary periods are taken before passing to the trace norm. Test failure in each interval implies failure with the same threshold for the pooled translates at the chosen times. The joint high-moment bound for the entire pool gives rate $c_p kD s^{-4}(s/\beta)^{p/2-1}$. For the prescribed $p$, $p/2-5\ge0$, hence the initial lower rate in Section 1. At order four this gives $c kD/(\beta n^3)$. For sparse tests, a color class supplies at least $c kD\beta^{-20}/s^4$ exceptions of that type, each with rate $c\beta^{2\eta}$ and selection entropy $O(\log\beta)$. The fixed elementary threshold uses rate $c kD\beta^{1-3p/4}$. Splitting into bounded categories, then $O(n^3+\log\beta)$ types and a binomial choice of the associated subset of times preserves the claimed exponent. All polynomial factors and the binomial entropy are absorbed by the stated lower bound on $H$. This works with the indicated consecutive candidate windows separated by one unused step. Keeping $\beta,H$ fixed while sending the auxiliary temporal period to infinity handles arbitrarily small requested physical windows relative to $q$ in the final transfer comparison.

## Fractional response

The inserted density at time $j$ depends on the present spatial array only. At fixed previous frames the next time links in the transformed variables have free product Haar law. Integration in reverse chronological order therefore normalizes this insertion even though $F$ is spatially nonlocal. Conditional sampling uses independent centered shortest noise logs, by inversion symmetry away from a Haar-null cut locus.

On a nonzero shell $r=1-c_*\lambda/\sqrt{\lambda+n^{-2}}$ satisfies $1-r\asymp 1/s$, $\lambda\lesssim s^{-2}$, so the squared row variance multiplier $\lambda\sum_{a<n} r^{2a}$ is $O(s^{-1})$. At low frequency the bound is $n\lambda\lesssim1/n$ without a singular decomposition at zero. The noise tail at $b/\sqrt s$ is thus $\exp(-c\beta^{2\eta})$ per site. Markov for the counts and union over times, orientations and dyadic pieces suffice. No spatial independence of the filtered fields is used. The initial set of entries exceeding $b$ has size at most $C_p D\beta^{-p\eta}$. With the tests and buffered neighborhoods the total exceptional count is at most $C D n^6\beta^{-17}$. The loss from bounded logs on these sites is negligible in the normalized second norm.

On a retained neighborhood the one-step plaquette and previous frame give the stated crude $C L B$ bound for the new spatial link. Summing the recurrence around an $l$-by-$s$ rectangle leaves the difference of the two spatial sums and the two time-line sums, with the time term in the sign of $d$. Replacing $\xi+Fa$ by $v$ has error $O(lL^2 B^2)$ by the local product formula and convolution tails. Expanding the entire transporter gives error $O(s^2L^2 B^2)$, consistent after division by $s$ because $n^{3/2}L^2B^2/b=O(L^2\beta^{-3\eta})$. The same estimate gives the transverse part from the spatial $s$-square. The nonzero-shell transverse inverse multiplier has absolute convolution norm $O(1/s)$ on the unnormalized square sum. The directional multiplier divided by $s$ is bounded below throughout $|\xi_i|\le2/s$ by the sine quotient, and is identically one at $s=1$.

For the longitudinal part take a block $a\le j<b'$ in the backward recurrence. For $H_j$ the shell multiplier, the exact summation rule is
\[
 \sum_{j=a}^{b'-1} H_j f_j
   =H_{b'-1}\sum_{j=a}^{b'-1}f_j
       +\sum_{j=a}^{b'-2}(H_j-H_{j+1})
                          \sum_{h=a}^{j} f_h .
\]
The one boundary and at most $s$ differences cost $C e^{-ca/s}$ in total convolution norm including spatial inverse sums. At the low piece rescaled derivatives of $P_0-I$ are $O(1/n)$ and no angular projection is used. Thus the claimed partial sums and shell estimates hold. Enlarging the spatial buffer by a constant times $\beta$ per time layer suffices since the inverse spatial operators for each summation can be composed into a single multiplier, and the auxiliary $F$ needs a separate such enlargement. Smooth localized kernels have arbitrarily small polynomial tails since $s\le n\ll\beta$, including the larger $n\le\sqrt\beta$ range for this tail step. For the initial term retain the second norm estimate (3) using contraction on the whole torus. On the exceptional sites a localized propagated initial term has a bounded convolution norm, so deleting these sites does not affect (5). These checks support the stated range of (4). A larger range needs additional straight transport estimates at intermediate times.

The exact control work/dynamics-resume/harmonic_gauge_check.py SHA-256 f46f3c571d5722a5493761896c2c6a9fb49dd2d83c3f4fabd93033a96eae9248 checks 640 scalar modes, 2,986 Abel blocks, 644 dyadic profiles and 3,438 rectangle identities, with 1,436 reversed Abel signs and 3,248 reversed rectangle signs detected. The control is finite. The argument above addresses the analytic estimates.
