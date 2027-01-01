# A flat alternative predicts a different resonance

The [diamond register](register.md) has five carbon nuclei in a seven-qubit preparation. Are their inferred positions three dimensional only because of one bad resonance? This page reports a deletion experiment on actual published numbers. The geometry result is conditional on a lattice, site identities and joint error limits. Its connection to entanglement requires a separate fidelity inequality and a common prepared state.

**With the main error limits, any one of the 108 carbon-pair readings can be wrong by an arbitrary amount and the five sites still cannot be coplanar.** Under the wider rounding limits, exactly one deletion admits a plane. It is the coupling between imaging sites **9 and 12**, corresponding to register spins **C1 and C3**. Every surviving plane then predicts an ideal dipolar magnitude between **0.81977127 and 0.82437674 Hz** for that pair. The [published mean](https://arxiv.org/pdf/1905.02095#page=13) is **2.52(6) Hz**. This retrospective prediction identifies a specific target for replication.

The weaker assumption that any one site is wrongly identified is a different problem. Several of its couplings could be affected at once. We also test the complete removal of the disputed site 19.

## What enters the calculation

The [data record](../quantum_ruler/data/frequencies.json) has three disjoint sets of 48, 24 and 36 frequencies. We read the off-diagonal carbon pairs of [Abobeih et al., Supplementary Tables 2–4](https://arxiv.org/pdf/1905.02095#page=11). A pair enters only if both electron projections give a numerical estimate. Count each unordered pair once. Use the **printed Table 4 mean and error**. Omit nitrogen, dashes, single-projection values and censored observations. These 108 readings involve 27 carbon labels. The two triangles were compared as a transcription check. They are duplicates of the same observations.

For instance the two printed estimates for 9–12 are 1.56(4) and 3.48(7) Hz. Their mean is 2.52. For 6–8 the printed centers 12.60 and 12.1 average to 12.35, while Table 4 gives 12.40(8). We retain Table 4 consistently. The difference is within the quoted error and motivates checking individual deletions. The quoted errors cannot by themselves guarantee the error model.

Use [the lattice conventions](lattice.md) throughout. In quarter-cell steps along the cubic axes, set $D=\|v\|^2$ and $s=v_x+v_y+v_z$ for the displacement $v$. In Hz the ideal magnitude is $A|s^2-D|/D^{5/2}$. Allow $5340\le A\le5370$ separately on each edge. A common scale in that range is included. Assume a physical step of at least 0.0891 nm, a [111] axis and the stated point-dipole model including all errors.

For a printed center $f$ and printed error $e$, bound the absolute difference between $f$ and the ideal magnitude by $2e+0.015f+0.55$ Hz, with $f,e$ in Hz. The wider case adds 1.5 units of the last printed digit, covering half a digit in the center and half in each copy of the error. These are deterministic hypotheses for **all retained readings at once**, including pulse, projection, calibration, labeling and model effects. The budgets and subsets were explored retrospectively. They carry no assigned confidence level.

## How far the carbon sites must extend

Width means the minimum separation between parallel planes containing all the specified sites between them. The planes can have any orientation. Diameter is the greatest pair distance. We minimize these two quantities separately. Entries are rounded down in nm.

| Geometric input | Sites tested | Main width | Main diameter | Wider width | Wider diameter |
|---|---:|---:|---:|---:|---:|
| 72 readings from the initial subgraph | 5 | 0.18072778 | 1.40314820 | 0.04548088 | 1.30949721 |
| All 108 numerical pairs | 5 | **0.28099244** | **1.69758299** | **0.06097929** | **1.56115811** |
| Remove site 19 from the 72, leaving 64 | 4 | 0 | — | 0 | — |
| Add four readings to those 64 | 4 | 0.02386424 | 1.24421378 | 0.00231331 | 1.15486799 |
| Remove site 19 from the 108, leaving 99 | 4 | **0.20999857** | **1.58136812** | **0.00897695** | **1.47755634** |

The 64-reading row has an explicit planar witness. Its diameter has not been optimized. Every positive entry has both a lower-bound computation and an attaining tuple in the relaxed geometry before conversion to nm. A match of a numerical lower bound does not make that placement the physical structure. Each of the two extremal placements at 108 readings with the main limits is also compatible with a common $A=5355$ Hz. Some wider-case witnesses use independent coefficients. The lower bounds remain valid if one common coefficient is required. We make no claim of sharpness in that smaller set.

These bounds apply to ideal lattice sites. If the frequency budgets already cover off-lattice motion and every actual position lies within $\rho$ nm of its assigned site, subtract $2\rho$ from each spatial bound and clamp at zero. Each projection changes by at most $\rho$, hence each directional width changes by at most $2\rho$. The same follows for distances by the triangle inequality. For example, a 0.01 nm position allowance leaves at least 0.04097 nm of width under the wider 108-reading assumptions. The small four-site wider bound does not survive that displacement. This is a separate sensitivity calculation.

## Four extra frequencies when site 19 is in doubt

The later [spin-imaging study](https://arxiv.org/pdf/2307.06939#page=27) notes a frequency-shift discrepancy at site 19. This motivates a stronger stress test than varying its reported position. Remove **all** incident readings and use only the other four carbon labels for spatial inference. Retain the seven-qubit state test on the original preparation. We do not discard a helper spin in that quantum calculation.

The 64-reading graph admits a plane $11x-7y+z=-20$. The following four existing entries restore the exclusion.

| Imaging pair | Printed mean in Hz |
|---|---:|
| 2–11 | 1.40(7) |
| 5–10 | 8.82(7) |
| 10–11 | 14.50(7) |
| 11–12 | 3.36(5) |

**Every proper subset of these four is insufficient when added to those 64.** Each three-reading subset has a stored planar extension at a single common coefficient of 5355 Hz even with the tighter tolerances. Any smaller subset is contained in such a triple. With all four entries, a plane is impossible even at the wider tolerances and with independent coefficients. This is inclusion minimality for these four additions. It does not assert that no alternative collection of three readings works.

## Searching the entire measured graph

The first 48 readings give 65,729 core tuples with the main bounds and 128,000 with wider rounding. Removing 19 from the core leaves 44 readings and respectively 11,479 and 18,935 tuples. Among these four-carbon cores, 19 and 23 tuples are flat. The [first enumeration](lattice.md) establishes completeness of these initial lists.

For each objective, visit the core tuples in increasing order of its exact squared value. A partial assignment determines finite domains for neighboring markers. The [network solver](../quantum_ruler/network.py) caches a candidate set indexed by the new label and all assigned neighbors linked by measured couplings. The strongest positive lower frequency bound gives the search radius. The cache is complete because every measured restriction to an assigned neighbor is in that key. It deliberately ignores collisions with unrelated markers until use. The recursion checks every collision against **all** assigned sites.

A rejected extension on any subset of markers rules out a joint one. To accept a candidate, run the simultaneous extension over all remaining markers and check the resulting integer coordinates against every reading. The earliest success is therefore a minimum. The full proof includes the positions, the exact squared minima and the number rejected by each subset before the first success. No fitted coordinates, assumed ordering by distance, nearest-solution rule or limit on the number of surviving marker configurations enters this argument.

## Testing one arbitrary bad reading

Let the allowed family be the union of the 108 sets obtained by omitting one reading. This includes a specimen for which every reading is valid. The claim concerns coplanarity only. The positive numerical distances in the table use their full retained inputs and must not be applied unchanged to this union.

For each deletion, first place the eight imaging sites 1 through 8. Change their order if a missing edge would remove the finite first anchor. Fix the origin, then sort the second displacement, which only removes coordinate permutations. All further extensions use every orientation.

Independently enumerate the sites for 9, 12 and 18 against those eight. Intersect their three measured mutual constraints, allowing the omitted edge to be arbitrary. Test the integer scalar triple product for 6, 9, 12 and 18 to vanish. This is necessary for a plane containing all five carbons, including degenerate cases. Reusing this list across deletions outside the first 44 readings is exact because the removed edge does not occur in that subproblem.

Try successive marker groups. A group can eliminate an assignment only if all its possible extensions have been tested. Skip any screen lacking a finite anchor. Add site 19, require the five-carbon plane and repeat the marker tests. If 9–19 itself is missing, the first four sites have already failed the marker tests for every flat assignment. Finally require a full 27-spin solution for every claimed counterexample.

* Main allowances give no surviving plane after any of the 108 deletions.
* With wider rounding, 107 deletions give no plane. Omitting 9–12 leaves 328 four-carbon coplanar cores. Six pass the first marker tests. Nine candidates survive adding site 19 and the next marker tests. Eight distinct five-carbon tuples admit all 27 sites. The eight also admit one common coefficient of 5355 Hz. They are listed in the certificate, with a full witness for one of them.

The counts refer to the fixed coordinate convention and enumeration order. They do not count physically inequivalent crystals or all completions of the markers.

## The repeat measurement

For the exceptional deletion all surviving carbon tuples lie in $x-y=-2$ in the selected frame. All give $v_{9}-v_{12}=(9,9,-13)$, hence $D=331$ and $s^2=25$. The prediction for the missing **ideal** magnitude is exactly

$$
 \left[\frac{5340\cdot306}{331^{5/2}},\frac{5370\cdot306}{331^{5/2}}\right]\ {\rm Hz}.
$$

Its upper endpoint is below 0.82437674 Hz. With the stated wider errors, the original value 2.52(6) gives a lower limit $2.52-0.12-0.0378-0.55-0.015=1.7972$ Hz, a gap over 0.9728 Hz. Treating the original reading as trustworthy here simply restores the full-data conclusion. It cannot serve as an independent validation if it is the potentially bad reading.

**Decisive experiment.** Independently relabel the pair, interleave both electron projections, vary the refocusing sequence and estimate the average with a total bound covering the transfer to the ideal dipole model. A trusted lower limit of at least **0.82437674 Hz** rules out the remaining planes under the one-bad-reading assumption. A common systematic error on multiple pairs would require a different analysis. Check consistency with a nonflat placement before announcing an exclusion. A measurement near 0.822 Hz would keep the exceptional planar alternative alive.

```sh
python3 -S -m quantum_ruler remeasure --lower 1.7972 --upper 3.2428
python3 -S -m quantum_ruler remeasure --lower .820 --upper .823
python3 -S -m quantum_ruler remeasure --lower 50
```

The repeat calculator compares exact squared bounds. It gives **excluded** only with a compatible joint nonflat example, **admitted** with a planar example, or **feasibility unverified** when the interval misses the plane but the small list of checked placements cannot establish consistency. The last outcome does not assert inconsistency. It uses the stored exhaustive proof as a numerical input. Rebuild that proof from the frequencies with `python -m tools.verify lattice`.

[Frequency tables](../quantum_ruler/data/frequencies.json) · [Proof with placements and deletion counts](../quantum_ruler/data/embedding.json) · [Search code](../quantum_ruler/network.py) · [Independent arithmetic checks](../tests/test_network.py)
