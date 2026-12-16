# Adaptive lifts and power accounting

Verified Stack+ packet 144c8da2a6ea124fb5788927404042490bb5911ded7b3ea8a1f4a3ffe8329d78 at work/wilson-resume/bridge-adaptive.md SHA-256 00f6116a8ddbf7c0076f77fa04a8114d7cfb86316d23ddc343fff8d4297cfb36. The proposed adaptive strengthening passes in the stated regime conditional on the fan estimate and second-moment frame rounding. It repairs the previous mismatch of the lengths required for the projected ground comparison and the comparison with the unprojected kernel.

## Central corrections and the dyadic charge

After the dual correction checked in bridge-center-geometry-return.md, the number of elementary faces whose canonical lift is not certified is bounded by
\[
  C\{Da^2+H(1+Da^2)^{2/3}\}\le C D a^{4/3}.
\]
Indeed $D=3H^3$ and $H\gtrsim a^{-2/3}$, so $Da^2$ is bounded below by a fixed positive constant. In the absence of a deck group this step is unnecessary. For a square at scale $s$, partition into four oriented half-size squares. By the product rule for paths along their common edges the parent holonomy is a product of conjugates of the children, in the covering group as well as below. Thus if the children are canonical lifts with distances at most $C\tau$, the parent is in the injectivity neighborhood at the identity. When its own projected defect is at most $\tau$, the local comparison of metrics gives distance at most $C$ times this new projected defect with the same constant as before. This avoids a factor growing with the number of levels. Otherwise use the bounded group diameter and charge the failure to a bad descendant, including possibly the square itself. Each damaged elementary face or graph correction can occur in $s^2$ relevant subdivisions. At scale $u$ the possible positions of the lower-left descendant corner are exactly $(s/u)^2$ per fixed axis pair on the torus, since $s\ll H$. Consequently the total possible extra cost has upper bound
\[
 C s^2 D a^{4/3}
 + C D a s^2\sum_{2\le u\le s,\ {\rm dyadic}}(u/q)^{1/2}
 \le C D a s^2\{a^{1/3}+(s/q)^{1/2}\}.
\]
Good squares retain their sum-of-squares bound, proving (A) with fixed constants for every scale. The deck correction need be chosen only once on the elementary mesh.

## Terminal weights and alignment cost

The angle parametrization of the weights is spherical. Its squared differential is a sum of squares of the angle differentials multiplied by products of earlier squared cosines. Hence its chord is bounded by the Euclidean length of the change in the angles. An edge across which an angle changes has one endpoint within $s$ plus one lattice step of a bad center, and the enlarged window covers the same bad average with at most a fixed volume factor. The same count controls the sites with $w_s\ne0$ for $s<q$. Thus (C) holds for positive thresholds, with identically zero scales omitted. Put $b_s=s^{-1}\|Y_s\|_2$. Choosing $\eta_s=\eta b_s^{2/3}/\sum_j b_j^{2/3}$ gives
\[
 \sum_s b_s^2/\eta_s^2=\eta^{-2}(\sum_s b_s^{2/3})^3 ,
 \qquad \sum_s b_s\le(\sum_s b_s^{2/3})^{3/2}.
\]
If every $b_s=0$ one uses just the largest terminal. Applying (A) gives
\[
 b_s^{2/3}\le C(Da)^{1/3}
   [s^{-1/6}+(s/q)^{1/6}+a^{1/9}].
\]
Both geometric sums are bounded, and $a^{1/9}\log(2q)$ is bounded as well. Together with $\sqrt D/q\lesssim\sqrt{Da}$ this gives the claimed order also after the fractional power in (B). The alternative prescribed thresholds in the packet work too. Any additive $O(H)$ cost in the squared frame rounding is absorbed by $D/q^2$ since $q\lesssim H$.

For the localized discrepancy (D), all ancestors at scale $s$ are within a fixed multiple of $s$ and their grid edges start at points congruent to the offset mod $s$ on the covering lattice. Each offset has at most a fixed number of such starts in the enlarged window. The mean square of the corresponding sum of local errors is thus bounded by $C L_s(x)^2$. Distinct offsets have disjoint seeds for a common edge lift as in bridge-normalization-return.md. The factors $1/2$ for the discrepancies through the refinements give $s^{-1}$, while the path comparison at a common seed retains the unweighted sum. The latter is controlled for terminals of positive weight by the total threshold budget. No lower covariance bound for zero-weight terms is required. For combining terminals one may split the discrepancy into the part with weights at the tail and the weight differences against the head field. Independence across terminals bounds the former by (D) and the latter by (C) times the uniform covariance upper bound. Whitening requires only the total covariance lower bound, supplied by the weighted sum of the positive-weight terminal bounds.

## Good pairs and multilevel entrance

At any good pair both spatial actions are at most $CDa$ from the elementary sum. The two frame alignments cost $CDa$ in squared chord. Restricting the relative gauge to balls of radius $\beta^{-1/2}$ adds $CD/\beta\le CDa$. With $h=z^{H^3-1-D}$, the Haar and kinetic normalization product gives $h z\exp(-CD)$ as in bridge-normalization-return.md, so the extra factor $z$ is absorbed by $\exp(-C\beta Da)$. Inserting the good set at both ends of each higher positive power and using its ground mass at least one half gives the same lower bound for all powers. On arbitrary endpoints the all-field lower cost is $C\beta D$. The preceding one-slice upper and outer-kernel bounds persist.

At the step from $ba$ to $a$ the restricted power exponent for a middle length comparable to $C_2/a$ has size $c C_2\beta Da$. This pays both the $C\beta Dba$ denominator cost and the $CD$ upper prefactor for $C_2$ sufficiently large at fixed $b$. The two first-hit windows of the preceding length fit with a fixed positive fraction left for the middle on taking $b$ large. Conditional on the initial and terminal hits the remaining bridge has no restrictions inherited from those first-hit events. Nested good sets across the varying dyadic cutoffs are unnecessary. Repeated failure costs are absorbed by the earlier exponents and $\beta Da\ge D$. At the final level the required length is $O(\beta)$ for both comparisons, and $\beta^2H^2\lesssim D$ when $H\gtrsim\beta^2$. No control through a physical infinite-volume limit is established by this exponent.

Run python3 -IB work/infrared-resume/adaptive_lift_check.py at SHA-256 298f7a0e48bdf276eafa033726d47278b7e79cbdbac0e11412e4e03e31617fea. It checks 30 exact descendant counts on nondivisible tori and 190 sparse dyadic threshold balances. Charging linearly in $s/u$ instead of quadratically failed all 20 strict subdivisions.
