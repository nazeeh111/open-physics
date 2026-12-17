# Review and strengthening of the local history comparison

Relative trace review. I verified the current Stack+ packet ab34b31bfde2e9a8d81e2770e34f57ab43d72d07133448362828885e80ac5fcf against work/channel14/history-cubes.md. I compared posterior-information.tex §§2–5,8, history-information.tex §1, posterior-distance.tex Theorem 1.1, uv-windows.tex §8 and the October sources specified below. The finite-torus assertions pass under their stated inputs. The stronger information statements in Parts IV–VI below avoid inferring an information bound from small total variation alone and can preserve the true coarse field for the whole exterior.

## I. Inputs and compatibility for arbitrary polynomial size

Use one history throughout, with exactly the upper and lower coupling, locality, chart, dissemination, positivity and density assumptions of posterior-information. In the pinned work/source-reading/YM/submissions/openai-20261028/submission/YM sources, RG/PathActions.lean lines 173–180 distinguish the weighted row sum in Bounds.rows with parameter C. RG/History.lean lines 182 and 213–216 feed the stage paths at the current level as its first coefficient budget under Conv.good. OPE/Therm/Request.lean lines 12–18 give the extra Offstage.jobs bound on paths, Offstage.strip on the inverse width, and Offstage.strain on the inverse linear clipping coefficient. This is the polylog bound needed on squared rows. The larger H^(1/J) budget of a two-slot loop atom has no β prefactor and does not enter this requirement. The hypothesis K(0)=I is useful for the later Gaussian estimate, whereas this replacement itself uses the direct plaquette term plus the regular coarse prediction to control the curl and gradient directions. These are checks of the inputs at that revision, without a rebuild of the complete external theory.

All lengths here are in steps of the fine member X of the given transition. For a deterministic changed-link set A of diameter at most b^K, add a polynomial neighborhood containing every repair box meeting an altered plaquette, plus margins of radius ρ=b^24, patch and tree widths and all target buffers. Each plaquette with chord >t_*/C₀ has probability negligible by §3 of posterior-information since t_*/C₀≫u₀. The union bound for this neighborhood has only polynomial cost. Mark the boxes once using the original field twice. Off the listed event there is no original mark in that neighborhood. The possible nearby extensions E_R from distant components need not be absent.

Apply §4 to one geometry with the start set enlarged to a ball of radius b^(K+31) around the target center. This does not change the size exception or any per-start count. The proof of Lemma walks has m a fixed small multiple of (ρ/(M B))^(1/2), order b^(21/2)/log b, and h a constant times H^(1/2). Thus even after O(b^(4K+124)) starts the failure probability is at most exp(−b⁵) eventually. The shortest circle grows faster than every fixed power by the calibration. Equivalently union over the starts in A itself. There is no restriction on the diameter of A elsewhere in the one-set argument.

In Lemma gaschange (i) the possible extra reads of up to two exterior components already enter the augmented walk. Graphs missing A cancel, and any differing term needs a flag at distance ≥ρ/2. The removal cost uses q⁴=O(b) and the global Lipschitz bound, independently of the distance between changed links. The connected estimate and summation over first visits end at C |A| exp(−cρ/B), still ≤exp(−b⁴) for the enlarged set. No successive interpolation of the replacements is needed. Every proposed filling making the changed plaquettes healthy remains compatible, since every bad box remains among the original marks. All flags are then identical and distant. Gauge fixing does not affect these tests.

For I the restricted local reference is normalized on fillings with every plaquette meeting A below the stipulated cutoff. This is a shell-measurable restriction. Terms of the truncated density not meeting A drop out. The oscillation of the discarded part is ≤b^(1+o(1)) |A| exp(−c l^C/B), negligible for l=log b and C>3, with B=ceil(l²). On any exterior admitting a good sample the oscillation estimate gives the normalized law on the healthy fillings up to a negligible factor. The true mass off the restriction is negligible only after averaging. The probability of exteriors without a good sample is bounded by the original failure probability, or one can integrate the conditional error directly against good realizations. At the finest level the untruncated Wilson density suffices.

## II. Posterior comparison and the Hessian

At fixed Y, the old tree Haar links are independent of the remaining Z coordinates and Y together by the joint density of §3. Reconstructing X(U) needs only tree paths in the two endpoint cells and the non-tree coordinates of links in U. The trees for X at distance ≥2w are disjoint. The chart replacement varies the free A_e in the full product of intervals at fixed Y. On the original good sample all predictors using these variables and all other relevant local additive terms are regular for every point of this product. Indeed every background plaquette is either trivial or conjugate to a coarse one up to sign, so all altered plaquettes satisfy d_f≤C u≪t_*/C₀. This remains true if the thin layer of exterior non-tree variables is set to its chart origin. Observation factors are deterministic before the final independent draws, and each other factor depending only on the far fixed data cancels as a constant. The truncation should retain squares, cutting the rows before squaring and retaining the complete selectors, as at (trunc). Use the logarithm of the Haar Jacobian with negative sign in the chart potential.

The direct and prediction parts give the squared derivatives with coefficient ≥cb/log b in (positive). Estimate (flat) controls the Euclidean gradient directions by the local prediction, including when some non-tree variations are fixed at zero. The tree paths, local rotations and patch multiplicities cost only polylogarithmic factors. The proof is local at each fine link and uses neither the total diameter nor the number of free variables. Thus the lower Hessian m=b/l^C holds after absorption of the residual b^(1/2+o(1)).

For the upper estimate, the first derivative square of a row costs b times at most the square of its weighted coefficient sum times a fixed polylogarithm. One can count anchors, columns and all powers from differentiation after truncating at l^C directly. This avoids assuming cancellation of any signs. All other derivative costs containing a small slot or prediction discrepancy have absolute row sum b^(1/2+o(1)), and the two-slot sum without b is b^o(1). The additive regular family costs O(l^C b^(−11/10)t_*^(−2)). Hence the absolute Hessian row and column sums are bounded by M=b l^C with a changed fixed C. First derivatives are ≤b² and the range R₀ is polylogarithmic. The same bounds hold for arbitrary subsets of the free variables and convex combinations of the four boundary choices.

To be explicit, enlarge C so m≥b l^(−C), M≤b l^C and R₀≤l^C. Take η=l^(−3C−2). Then M(exp(η R₀)−1)≤m/2 at late b. The weighted integration by parts on the rectangle gives prefactor 2/m and exp(−η dist) exactly as in posterior-information §5. This uses the product-interval Neumann conditions, with no differentiability of any external selectors. Take w=l^(3C+6). After freezing the target and the thin external boundary, every free term depending on either choice is supported in its R₀ neighborhood. None meets both. Subtracting the free-origin value makes the four potentials a base plus two separate changes. The mixed log-integral derivative is the covariance of these changes, bounded by (2/m) exp(−ηw/3) times b^O_K(1) from gradients and free volume. The zero-origin mixed difference itself vanishes by locality. This proves a uniform logarithmic cross ratio, including target prior factors that depend on the boundary only through local terms. After normalization the ratio bound gives TV comparison with the marginal at the background boundary.

No conditioning on a rare value has been converted into a uniform probability statement. The restrictions and geometry costs are averaged against the true law. The auxiliary good-sample estimate holds uniformly in target values inside the chart, and the external and internal choices are arbitrary there. The background construction requires only Y on U enlarged by w. Independent tree Haar coordinates restore the original links. Conditioning down onto all Y and X at distance at least 2w preserves the averaged bound by contraction.

## III. Large scales and order of limits

Write d_j=a_i/a_j. With d_j≤b_j^100 all sizes are polynomial in b_j, and the constants on the larger fixed powers needed for the walk count present no difficulty. For d_j>b_j^100 the additional width w_j≥d_j^(1/2)/b_i≥b_j^49 suffices. In this range d_j≤b_j² w_j², and each near shell of the exterior at distance n from its omitted interior has size at most a fixed polynomial of b_j,w_j,n independent of the torus. For n≥c w_j, split the exponential exp(−c b_j^(−12)√n) in half. One half absorbs every fixed polynomial of b_j,w_j,n and the other has a summable tail with negligible dependence on b_j. Use the distance-summed version of the posterior estimate, as in history-information §1. A single use of posterior-distance Theorem 1.1 with D=min D_x would leave the exterior volume prefactor.

The physical width sum is O(a_i(log b_i)^A) since b_j=b_i+s₀ log d_j and d_j≥3^(j−i). The same applies to the data halos of the forward kernels. The sum over levels of any sufficiently high negative power of b_j is negligible to any prescribed order after increasing that power, by b_j≥b_i+c(j−i). Thus the specified iteration fits the r,R regime. Its relative simulation errors add by contraction. It claims equality of joint distributions of the two tested histories up to negligible error. Resampling forward from simulated finest restrictions need not reproduce the actual coupling with the starting V_i. The following stronger claims give an alternative when retaining that coupling matters.

## IV. A polylogarithmic conditional information estimate

The same proof gives two small conditional relative entropies under the same assumptions. Write η_b for errors smaller than every inverse power of b, allowing different constants at each occurrence. For a polynomial-size target U, choose its shell as in I and J_U the coarse links within the enlargement of II. For any remote fine set V disjoint from the doubled enlargement the estimates are

    I(X_U ; X_outside-shell | X_shell) ≤ η_b,
    I(X_U ; X_V, Y_{J_U^c} | Y_{J_U}) ≤ η_b.

Here outside-shell excludes U too. Replace either auxiliary predictor by the true conditional marginal given its short list, costing at most twice the original averaged TV error by contraction and the triangle inequality. Both conditional densities are bounded above by exp(K_U) and below by exp(−K_U) relative to Haar on U with K_U≤Cb l^C |U|. Indeed condition first on all remaining X. The log variation of W_X is ≤Cb|U| by (lip). If also conditioning on all Y, couple all the primitive random choices in the two evaluations of K by the same seeds. Only O(l^C |U|) output likelihood factors can change by locality. Each ratio costs exp(Cb) by the final draw, independent of the irregular branch. Integrate the resulting pointwise inequality over the seeds. Conditioning down preserves the two bounds. For the two densities f,g, Jeffreys divergence gives

    D(f∥g) ≤ ∫(f−g)log(f/g) ≤ 4 K_U TV(f,g).

Thus the average cost remains negligible. This step applies to the two true marginals even though the auxiliary chart predictor itself has zeros. It yields a strengthening over a bounded-test error without introducing dimension factors from the remote variables.

## V. Keeping all of the exterior conditionally on the coarse field

Suppose V is the whole exterior and its omitted interior has polynomial size. Enlarge the output buffer to W=20w, increasing w if necessary to dominate each local prediction halo by a factor of 100. Put J_V equal to all coarse links within W of V. Then

    I(X_V ; Y_{J_V^c} | Y_{J_V}) ≤ η_b.

Here is a proof avoiding a volume loss. Let d be the distance to V. Use a shell A of fine links 6w≤d≤12w, with I₀ the deeper inside (d>12w) and O₀ the nearer exterior (d<6w), including V. Split Y into Y_in with d>9w and Y_out with d≤9w. All rounded indices can use one step of slack. The mixed estimate of IV on A gives I(X_A ; Y_{J_V^c} | Y_{J_V})≤η_b by the chain rule since the short conditioning list for A lies inside J_V. The inside-shell estimate on I₀ gives I(X_{I₀};X_{O₀}|X_A)≤η_b, likewise by keeping the extra shell coordinates in the second argument and then using the chain rule.

For each good shell value X_A, every frame and prediction close to the dividing surface d=9w is deterministic and regular before the independent final draws. It suffices that all plaquettes read by those patches have chord ≤u₀, an event measurable on A with failure probability η_b by the polynomial union. The local axial gauge and path estimate of Lemma regular give the regular choices there without any condition on Y. Any shared primitive randomness between the two sets of output links would have to be in these patches. Thus given X_A, the two sides receive independent local channels producing (X_{I₀},Y_in) and (X_{O₀},Y_out). This is conditional product of the channels given the inputs. The inputs themselves can still be dependent.

At each such good X_A, data processing and the chain rule bound

    I(X_V ; Y_{J_V^c} | Y_{J_V}, X_A fixed)
      ≤ I(X_{I₀},Y_in ; X_{O₀},Y_out | X_A fixed)
      ≤ I(X_{I₀} ; X_{O₀} | X_A fixed).

For the first inequality peel off Y_in∩J_V and Y_out, since the entire output Y_{J_V^c} lies on the inner side. For a bad shell use the crude bound Cb |J_V^c| from the final independent likelihoods of these inner Y links, conditioned first on input and all predictions. That size is polynomial and the bad shell probability is negligible. Integrate and use the estimate for X_A in the first paragraph. This proves the displayed assertion. This argument also works with irregular or nonsmooth choices away from the dividing surface.

For a separated inner U, the conditional divergence of (X_U,X_V) given full Y from the product of the two local true marginals based on J_U,J_V equals

    I(X_U ; X_V,Y_{J_U^c} | Y_{J_U})
      + I(X_V ; Y_{J_V^c} | Y_{J_V}).

It is negligible by IV and the exterior bound. This preserves Y itself, even in the exterior application. At the long steps use the summed-distance estimate for the two terms instead, with the same summability as in III.

## VI. History information and an alternative iteration

For disjoint enlarged lists, use the exact identity

    I((X_U,Y_{J_U});(X_V,Y_{J_V}))
       = I(Y_{J_U};Y_{J_V})
         + I(X_U;X_V,Y_{J_V}|Y_{J_U})
         + I(Y_{J_U};X_V|Y_{J_V}).

The two extra terms are bounded by the previous conditional estimates since J_U and J_V are disjoint. Thus one descent of one level gives a negligible additive mutual information error. Iterate to level i. The original two histories are generated by independent channels on the two appropriately enlarged finest restrictions, so data processing gives the same bound there. For a final exterior one more use of I in its information form at level i reduces the right side to I(X_small;X_shell)+η_{b_i}, where the finite shell separates the small test and the exterior and has diameter O(R). This use of a shell avoids passing an upper bound through a limit of arbitrarily large right-hand variables.

Alternatively, start with the actual V_i law and simulate the enlarged finer restrictions using the products of the two local reverse kernels at the successive levels. The chain rule for the path law gives total relative entropy error bounded by the sum of the two conditional divergences in V at all steps. Indeed the true reverse conditional given the entire coarser history is the reverse conditional given the immediately coarser full field, by the forward Markov property. When only the enlarged coarser restrictions are retained, condition down by convexity of relative entropy. The proposed product predictors depend on these retained restrictions. This construction includes V_i and preserves its true coupling to the measured histories up to the stated error. It avoids generating V_i twice.

The simpler TV-only proof in the packet does not need IV–VI. The stronger information bound still requires separate control of a level-i mutual information before it gives a useful decay rate. In particular a TV approximation of a measure by a low-rank signed kernel is not automatically an upper information bound.
