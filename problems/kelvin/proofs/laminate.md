# An exact comparison for every binary layer sequence

## What this test does

Take any doubly infinite binary sequence b. A 1 indicates the absence of one of four sites in a layer. We give a specific partition into equal volumes for each sequence. Let N be the number of sites in an interval of layers, per transverse repeat, and t the number of ones. Write S for summed full areas per cell. For periods, repeat a word as often as needed to return the axes and transverse origins. Exact cycle sums for the second comparison require periodic replacement boundaries in all directions. For arbitrary sequences the lower estimates hold on long intervals with a subtractive error O(1/N) for transverse averages (or transverse lower limits). In boxes of transverse widths X,Z use O(1/N+1/X+1/Z) instead. All constants in the label estimates are uniform in the sequence.

1. **Constructed family.** For the explicit unit-volume construction below, S ≥ S₀ + 0.146 t/N. Here S₀ lies in (5.29695057802, 5.29695057810). The entire family loses to the polynomial A15 construction in witness.md.
2. **Freely curved films with confined junctions.** Start with the *uncorrected* power diagrams below, including their prescribed lattice spacings. Keep their labeled incidence. For each edge assume an endpoint-compatible Lipschitz parametrization of its replacement, within distance 0.006 of the straight edge pointwise and with length at most 1.2 times the old length. Allow arbitrary oriented piecewise smooth films with those boundaries and require a genuine partition with unit volumes. Then S ≥ 5.2889 + 0.12516 t/N. The comparison uses no parametrization or curvature bound on a film interior. In the nonperiodic case one can use counts by labels anchored in a large box, or the relative perimeter density for uniformly bounded cells staying a uniformly bounded distance from their anchors. For relative perimeter, the extra localization width is fixed for the competitor. For that conclusion, take the infimum density of t/N in growing layer intervals or just use t/N ≥ 0.

This is a comparison within explicitly specified families. Junctions outside the stated constraints, other site rules, defects with a different connectivity, or unconfined equilibria are not covered. An all-zero sequence here is close to the flat A15 power diagram. Its small rational volume corrections are included in statement 1. Neither statement proves its optimality in an unrestricted topology.

## The rules

For convenience use integer coordinates and divide all lengths by 16 at the end. A unit-volume cell has raw volume 4096. The transverse repeat is 32 in x and z. For an even index j the active coordinate is z, for odd j it is x. Start in a transverse frame and shift it by 16 b_j in the active direction before placing the layer, interpreting shifts modulo 32. A global choice of origin or exchange of x and z is immaterial.

* In the plane at height y_j put sites a,b at ±8 on the active axis of this frame. If b_j=0 also put site z (a label) at 16 on the other axis.
* Set y_(j+1)−y_j = 16−2(b_j+b_(j+1)). Between these planes, at the mean height, put site i_j at (16,16) relative to the current transverse frame. This belongs to layer j for accounting.
* Use weights W_a=W_b=240 b_j, W_z=254+400(b_(j−1)+b_(j+1)), W_i=−1100(b_j+b_(j+1)). Minimize squared raw distance minus W/100 over the lift.

In m layers with t missing sites, N=4m−t and the raw volume per transverse repeat is 4096 N up to an endpoint correction, exactly in every period. The rule is intrinsic to a binary sequence. In the motivating numerical code a registration change followed by the triangle indicator gives the two bits for each square or triangle row. Shifting the origin by one bit interchanges their roles. The numerical seeds use different spacings and weights. The exact proof uses only the above rules.

For every seven-bit word around a layer, layers.py computes each central power cell. Its coordinate x relative to its site satisfies 200 r·x ≤ 100 |r|²+W_center−W_other for displacement r to another site. Only displacements of length less than 30 are used. The retained images and their weights are fully determined by these seven bits. Indeed the plane spacings are at least 12, and the midpoint from a plane to the next is at least 6. The outermost planes at three steps are at least 30 away even from a central midpoint. The outermost possible midpoint on the negative side is at distance at least 30 from the central plane. Each transverse direction needs only the two representatives around zero. The code verifies positive slacks at the center, enumerates triples, checks simplicity and orients every face cycle. The positive multiples of active normals forming the area vectors sum to zero and span, proving boundedness. The vertices have norm below 14. All omitted inequalities then hold strictly since the range of W/100 is at most 32.54 and d²−28d≥60 for d≥30. This local test constructs the full diagram in the infinite lift. It also checks the face counts. The pair has 14 faces each for a zero bit, 12 each for a one. The optional site has 12. The interstitial site has 14+b_j+b_(j+1). All polygons have five or six sides and each cell has twelve pentagons.

Consequently in a cyclic word with u adjacent 11 pairs, the numbers with 12,14,15,16 faces are respectively

    m+t, 3m−4t+u, 2(t−u), u.

## Exact volume correction

Use signed excess over 4096, positive when the site needs to lose volume. Write p_j for the combined excess of the sites in the plane, q_j for the interstitial excess in the layer. Treat a seven-bit window as a directed edge from its prefix to its suffix of length six. The verifier solves exactly on all 128 edges

    L(prefix) − L(suffix) = p_j + q_j.

One initial value is set to half the planar excess on the all-zero sequence. Propagation and a check of every repeated assignment give a rational solution. Set L_j=L(prefix). Each of the n=3−b_j sites of the plane with individual excess e sends e/2+(L_j−p_j/2)/n to the preceding interstitial orbit and e/2−(L_j−p_j/2)/n to the following one, splitting each amount equally over two faces. Negative amounts flow in reverse. These four faces are checked in the code. Every planar excess vanishes. The interstitial orbit receives p_j−L_j+L_(j+1)=−q_j. Transverse periodicity ensures this holds at each site of that orbit.

On a face with oriented vector area V from a planar site at 0 toward an interstitial site at r, let c be the vertex average. To send h through this face replace it by a triangular fan with center

    x = c + a(o−c),    a = 3h / (V·(c−o)),    o = 0 for h≥0, o=r otherwise.

The swept pyramid has signed volume h. The check gives 0≤a<0.1256. Each pyramid stays in the corresponding original face cone, so their interiors are disjoint. The new faces agree on all edges. Direct oriented triangle tests also verify the new area vectors point away from the respective sites. This gives the promised equal volumes, even for an aperiodic word.

## A boundary inequality that forgets film interiors

On a physical interface f let n_f be its constant unit normal in the original power diagram, with any consistent orientation. The area of an oriented film is bounded below by its vector area dotted with n_f. By Stokes, the change of vector area is the sum of the signed vector areas of the ruled ribbons swept by its boundary edges. The paths of the vertices cancel in each polygon. For an edge with old length l and new length l′, linear interpolation of the two parametrizations sweeps area at most ρ(l+l′)/2 at pointwise displacement ≤ρ. At a triple edge the same ribbon occurs on three films. Choosing the signs cyclically, the coefficient is a signed sum of the three original unit normals. Its norm is

    g = |unit(r) + unit(s−r) − unit(s)|,

where 0,r,s are the three incident sites in local coordinates. Each physical edge is counted three times over cell edge lists. Full surface counts a shared face twice. Hence a valid loss from the original sum of full areas is

    (2/3) · 1.1 ρ · Σ_cell Σ_edge l g.

Periodic sums count the incidences in the lift. For finite windows the unused signs at the boundary cost at most a constant per boundary cell, since all original edges have uniformly bounded lengths. In three-dimensional windows one can first drop faces touching labels outside, at a loss only of their bounded reference areas. Every interior edge has the full cancellation. Taking interior labels a fixed distance from the box boundary gives the relative perimeter estimate under the stated localization assumption. The same argument applies to general oriented rectifiable films with the indicated boundary as currents when the vector area is counted with the physical multiplicity.

## Finite check

Run python3 -B proofs/laminate.py. Rounded integer costs are in trillionths of full area. Areas come from vector lengths divided by 256, lengths from vector lengths divided by 16. Integer square root of the floored rational squared quantity gives a lower bound, one more unit gives an upper bound. The vector for g uses three integer-normal approximations, each with component error at most one unit. The program adds seven units after the last square root, covering 3√3 and rounding. Thus the loss is rounded up. For the corrected construction start with the original full cell sum and add twice the change on each altered face, charged to its planar end. This may move a bounded cost across a window boundary. The program explicitly subtracts two extra units per changed face from the lower cost because the original area being subtracted was rounded down. All comparisons below are on true quantities bounded by those integers.

For edge w let b=w[3] be its middle bit, c_w a lower cost after correction or after deducting the loss. Let c_* be the exact all-zero layer cost for the corrected construction, and the all-zero cost after subtracting the *same computed upper loss* for the ribbon bound. An upper integer U for c_* is available. Compute

    E_w = 4 c_w − (4−b) U,

setting E exactly zero for the all-zero window, where the true comparison is an identity. Check integers h_v at the 64 vertices satisfy

    E_w + h_prefix − h_suffix ≥ 4 λ b

on all 128 edges. The program proposes these integers by repeated shortest-path relaxation and checks every inequality. On a cycle their differences sum to zero. On any interval they leave a bounded endpoint error. Divide by four and sum to obtain a total cost at least N c_*/4 + λ t up to that error. The output gives λ=0.146001383971 after volume repair. At ρ=0.006 it gives λ=0.125166083195 and an all-zero reference lower cost of 21.155961256924 per layer. At ρ=0.007 this last method already loses the desired exclusion on the pure reference. None of the learned coefficients in the simulation campaign enters this calculation.
