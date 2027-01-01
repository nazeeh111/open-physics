# What the qubit alone tells us

[Illustrated paper](../paper/rows.pdf) · [Lean statement](certificates/CQC/JoinedPurity.lean) · [Successful build](https://github.com/nazeeh111/open-physics/actions/runs/53112064691/job/164468003720) · [Map of the 327 rectangles](Hosted.md) · [Full preprint](../paper/cover.pdf)

**Larger verification.** The [734-row proof](Reach.md) includes these rows and the [previous 599](Selection.md). The new endpoint is $38401/64000$. The counts below refer to the 327-row proof.

**If the two eigenvalues of Alice’s qubit lie between 0.34 and 0.66, Lean proves the inequality for every allowed choice of bases.** The result applies at every rank, including states with entanglement, repeated eigenvalues, zero eigenvalues and empty outcome columns. It requires no assumption on Bob’s marginal.

The exact test is slightly stronger. Write $P=\operatorname{tr}(\rho_A^2)$ for the sum of the squared eigenvalues of the qubit. The theorem `from_checked_purity` applies whenever

$$
 P\le\frac12+\left(\frac{22641509}{100000000}\right)^2=0.5512637929797081 .
$$

For instance, $0.34^2+0.66^2=0.5512$. The theorem takes the four unitary bases, their local overlap conditions, positivity, trace one and the purity bound. It expresses the result in bits using the actual measurement probabilities and spectral entropies. It has no pending numerical premise. The purity condition is sufficient. States outside this range are covered by the unrestricted computer-assisted preprint.

## Why the test works

Give the two qubit outcomes scores $+1,-1$. If the probabilities of Alice’s first outcome are $p,q$, put

$$
 x=\min(|2p-1|,|2q-1|),\qquad z=\max(|2p-1|,|2q-1|).
$$

The two observables point along perpendicular directions. The squared length of the Bloch vector is $2P-1$. Projecting onto the plane of the two measurements gives $2x^2\le x^2+z^2\le 2P-1$. This is the [purity calculation](certificates/CQC/LightPurity.lean) for arbitrary complex bases.

The purity test implies the first of three sufficient conditions. The other two can still apply when the qubit has larger purity. All endpoints are included.

| Smaller absolute mean $x$ | Larger absolute mean $z$ |
|---:|---:|
| at most 0.22641509 | at most 0.40 |
| at most 0.195 | at most 0.60 |
| at most 0.16 | at most 0.62 |

For $z\le0.20$ the proof uses the [central square](Regions.md). Above it, 256 of the 327 rectangles form six bands. The [geometric proof](certificates/CQC/ReachGeometry.lean) joins adjacent rectangles along full edges. The [case split](certificates/CQC/ReachLocation.lean) uses $x\le z$ to handle the short bottom corner.

| Horizontal interval | Vertical interval | Rectangles |
|---|---|---:|
| 0 to 0.215 | 0.20 to 0.25 | 35 |
| 0.215 to 0.22641509 | 0.2125 to 0.25 | 3 |
| 0 to 0.16 | 0.25 to 0.50 | 80 |
| 0.16 to 0.22641509 | 0.25 to 0.40 | 53 |
| 0.16 to 0.195 | 0.40 to 0.60 | 34 |
| 0 to 0.16 | 0.50 to 0.62 | 51 |

## The gap and its equality cases

Write $I_Q,I_R$ for the two classical mutual informations, $I_{AB}$ for the quantum mutual information and $G=I_{AB}-I_Q-I_R$.

* **Sign and equality.** The [joined theorem](certificates/CQC/JoinedPurity.lean) proves $G\ge0$ and characterizes equality on all 327 rectangles and on the three regions above. Equality means a product state or a record in one of the measured settings, as defined in [Theorem 1.1](../paper/cover.pdf). On the row union, the [physical theorem](certificates/CQC/RestoredApplication.lean) also gives $G\ge r I_{AB}/(1+r)$, where $r=x^2(1-z^2)/400\,000\,000$. If $x>0$, equality forces a product.
* **Two informative tables.** The [product estimate](certificates/CQC/ReachPhysical.lean) gives $G\ge10^{-10}I_Q I_R$ throughout this region for $z\ge0.20$. For $z\ge0.25$ the divisor improves from 10,000,000,000 to 6,400,000,000. The [80-row theorem](certificates/CQC/SectorResult.lean) states this stronger bound in bits for the central block. The [supplement](certificates/CQC/ReachEstimate.lean) uses the [three-column estimate](../paper/columns.pdf) to include $z\le0.20$ in the first product bound. Its separate replay takes the statement of `Reach.confirmed` as input. The [joined product theorem](certificates/CQC/RadialExisting.lean) discharges that premise. Both the whole region and the qubit purity criterion have this bound in bits.
* **Area.** The [integer proof](certificates/CQC/Projected.lean) compares all 53,301 pairs of rectangles for disjoint interiors. Clipping to $x\le z$ changes rows 1746, 1747, 1750 and 1751. The clipped area is exactly $0.09826743299928765$, just over a quarter of the sector area $\pi/8$. This fraction concerns the bias plane alone. It assigns no probability measure to density matrices.

The entangled state on page 6 of the [paper](../paper/rows.pdf) has rank two and both tables carry information. Its gap lies strictly between 0.231257734543 and 0.231257734544 bits. The [rational check](certificates/rows_example.py) verifies both basis pairs, the partial transpose, the spectra and all twelve probabilities. Zero eigenvalues contribute zero.

## What was proved together

The [327-row proof](https://github.com/nazeeh111/open-physics/actions/runs/53086465131) joins 321 U rows, three B rows and three T rows. The [77 comparison proofs](https://github.com/nazeeh111/open-physics/actions/runs/53092263210) and the [integrated application](https://github.com/nazeeh111/open-physics/actions/runs/53112064691) connect those tests to the physical statement. We compared 209 source digests and the corresponding 435 named dependency reports, following seven more reports from two helper modules. All 442 names are distinct. The reports use only the standard Lean foundations of propositional extensionality, choice and quotient soundness.

A [further build](https://github.com/nazeeh111/open-physics/actions/runs/53131298635) applies the three-column argument on the central square and proves the product bound throughout the same region. Its replay checked 27 declarations with no repetitions or exclusions. The 10 declarations in [RadialControl](certificates/CQC/RadialControl.lean) test the geometry of a proposed 496-address list. They add no arithmetic proofs of individual rows.

For this list the unrestricted [table theorem](Table.md) still needs proof of both numerical conditions at each of 1,426 other addresses. Independent [integer programs](../checks/cover/replay-tables/README.md) checked all 1,753 rectangles. The preprint awaits external peer review.

## Reproduction

Use Python 3.11 or later in the [pinned Lean 4.19.0 project](README.md#reproduction). From the `lean` directory, the following commands check the entangled example, the integer endpoints and the join geometry. Use a new output directory.

~~~sh
out=$(mktemp -d)
python3 -IB certificates/sector.py
python3 -IB certificates/rows_example.py
python3 -IB certificates/hosted_map.py
python3 -IB certificates/reach_geometry.py
python3 -IB certificates/test_reach.py
python3 -IB certificates/sector_archive.py --emit "$out/rows"
~~~

The last command extracts the exact 1,789 proof modules and two joins from the [source archive](certificates/sector-327.json.gz). To regenerate the full project and check its sources against the [hosted transcript](certificates/hosted/physical.txt), use the next two commands.

~~~sh
python3 -IB certificates/sector_project.py --prepare "$out/proof"
python3 -IB certificates/verify_physical.py "$out/proof/CQC"
~~~

The second digest on each `JOIN` line identifies the Linux compiler object. This [source comparison](certificates/verify_physical.py) checks the first digest, declaration names and reported dependencies. To check the proofs themselves, run Lean. The full calculation needs substantial memory, disk and CPU time.

~~~sh
(cd "$out/proof" && lake exe cache get && LEAN_NUM_THREADS=1 lake build CQC.JoinedPurity)
~~~

To reproduce the product extension from the same project, add the exact sources and build the result. The [driver](certificates/product_project.py) compares 237 source digests, checks the import graph and installs only the missing modules. It leaves the original proof inputs intact.

~~~sh
python3 -IB certificates/product_project.py "$out/proof"
(cd "$out/proof" && LEAN_NUM_THREADS=1 lake build CQC.RadialExisting CQC.RadialControl)
~~~

The [pinned workflow](https://github.com/nazeeh111/open-physics/blob/d611587e6f7597fd95dc974ce0fc25e8c63beb60/.github/workflows/cqc-application.yml) reused compiler objects on Linux. The source route above does not need a hosted cache.

For the separate five-module replay, first build the [26-row component](Filled.md#reproduction). If the resulting library is at `$out/region/lib/CQC`, use

~~~sh
lake env python3 -IB certificates/reach_replay.py "$out/reach" \
  --library "$out/region/lib/CQC" --recheck
~~~

The [negative tests](certificates/test_reach.py) reject eight damaged transcripts and 512 gaps introduced along band edges. The [driver](certificates/reach_replay.py) compares 19 [dependency reports](certificates/reach-axioms.txt). The kernel replay accepted all 296 declarations, including 291 theorems, with no exclusions. These local implications take the row tests as a premise. The hosted result supplies that premise. See the [product build transcript](certificates/hosted/product.txt) and [dependency reports](certificates/radial-axioms.txt).

## Sources and credit

[LaTeX](../paper/rows.tex) · [Coverage figure](../paper/extent.tex) · [80-row mosaic](../paper/mosaic.tex) · [arXiv source with integer endpoints and exact checks](../paper/arxiv/rows.tar.gz)

Nazeeh Abdul-Hadi selected the problem and directed the investigation. OpenAI Codex developed the arguments, computation, formal proofs and exposition in two coordinated sessions. The [parallel verification work](https://github.com/nazeeh111/open-physics/commit/754d45918f97612d4cf7e27a672babdf91493b7c) supplied the hosted reductions, the 80-row theorem, the area calculation, the final integration, the seven-page paper and the [joined product proof](https://github.com/nazeeh111/open-physics/commit/c99fa5f95862136ef28dbebeb87367f30e1c03ff). The companion work supplied rows 1292–1296, the six-band proof, the purity and quantitative implications, the source comparison and the separate replay.

[Zhang and Qian, version 4](https://arxiv.org/abs/2608.14806v4) treat a fair qubit readout and a particular equal-weight two-ray family. [mxym/math PR 48](https://github.com/mxym/math/pull/48) treats states classical on either side and a separate five-dimensional question. See the [comparison by statement](../PRIOR.md).
