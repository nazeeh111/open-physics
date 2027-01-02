import PQSP

#check PQSP.quadratic_upper
#check PQSP.two_thread_upper
#check PQSP.two_thread_lower
#check PQSP.uniform_upper
#check PQSP.uniform_lower
#check PQSP.serial_notch_lower
#print axioms PQSP.quadratic_upper
#print axioms PQSP.two_thread_upper
#print axioms PQSP.two_thread_lower
#print axioms PQSP.uniform_upper
#print axioms PQSP.uniform_lower
#print axioms PQSP.sum_free_mass
#print axioms PQSP.serial_notch_lower

#check PQSP.Profile.flatten
#print axioms PQSP.Profile.flatten
#print axioms PQSP.Six.obstruction
#print axioms PQSP.Six.location
#print axioms PQSP.Six.two_type_bound

open Polynomial PQSP.Six
-- Check the exact degree, upper and lower quantifiers and the *independent*
-- evaluation points in the finite comparison.
example :
    ∃ a : ℝ, 0 < a ∧ (normalized a).natDegree = 12 ∧
      (∀ x : ℝ, 0 ≤ (normalized a).eval x) ∧
      (∀ x : ℝ, |x| ≤ 1 → (normalized a).eval x ≤ 1) ∧
      (∃ x : ℝ, |x| ≤ 1 ∧ (normalized a).eval x = 1) ∧
      ∀ F G : ℂ[X], F.natDegree ≤ 3 → G.natDegree ≤ 3 →
      (∀ x : ℝ, (normalized a).eval x = ‖F.eval (x:ℂ)‖^2 * ‖G.eval (x:ℂ)‖^2) →
      ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ 8 < ‖F.eval (x:ℂ)‖ * ‖G.eval (y:ℂ)‖ :=
  PQSP.Six.obstruction

example (a b : ℂ) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
    ∀ r : ℕ, r ≤ 3 → ∀ V : ℝ,
      (∀ x : ℝ, |x| ≤ 1 → distance a s x ^ r * distance b t x ^ (6-r) ≤ V) →
      ∃ p q : ℕ, p ≤ 3 ∧ q ≤ 3 ∧ p+q=r ∧
        ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
          (distance a s x ^ p * distance b t x ^ (3-p)) *
          (distance a s y ^ q * distance b t y ^ (3-q)) ≤ 8*V := by
  obtain ⟨s,hs,ha⟩ := PQSP.Six.location a
  obtain ⟨t,ht,hb⟩ := PQSP.Six.location b
  exact ⟨s,t,hs,ht,fun r hr _ sup => two_type_bound ha hb r hr sup⟩

#check PQSP.Clearance.separated_cost
#print axioms PQSP.Clearance.separated_cost


#check PQSP.Profile.radial
#print axioms PQSP.Profile.radial
#check PQSP.Join.sample
#print axioms PQSP.Join.sample
#check PQSP.Join.coverage
#print axioms PQSP.Join.coverage

#check PQSP.Joint.lower
#print axioms PQSP.Joint.lower
#print axioms PQSP.Joint.expansion

#check PQSP.Margins.independent
#print axioms PQSP.Margins.independent

#check PQSP.Margins.start
#print axioms PQSP.Margins.start

#check PQSP.Margins.reserve
#print axioms PQSP.Margins.reserve

#check PQSP.Margins.traverse
#print axioms PQSP.Margins.traverse

#check PQSP.Contacts.transfer
#print axioms PQSP.Contacts.transfer
#check PQSP.Contacts.free
#print axioms PQSP.Contacts.free
#check PQSP.Contacts.flip
#print axioms PQSP.Contacts.flip
#check PQSP.Contacts.round
#print axioms PQSP.Contacts.round

#check PQSP.RingPrice.all_bins
#print axioms PQSP.RingPrice.all_bins
#print axioms PQSP.RingPrice.one_bin
#print axioms PQSP.RingPrice.free_count
#print axioms PQSP.RingPrice.sorted
#print axioms PQSP.RingPrice.combine

#check PQSP.Reflection.both
#print axioms PQSP.Reflection.reflected
#print axioms PQSP.Reflection.both
#print axioms PQSP.Reflection.integer_band

#check PQSP.Arms.exchange
#print axioms PQSP.Arms.site
#print axioms PQSP.Arms.separate
#print axioms PQSP.Arms.changed
#print axioms PQSP.Arms.lower
#print axioms PQSP.Arms.opposite
#print axioms PQSP.Arms.exchange

-- Verify which quantities are upper bounds and which terms carry signs.
example (U L x y e : ℝ) (he : 0 ≤ e) (hl : L ≤ U) (hL : L ≤ 1+e)
    (hx : x ≤ max (1/2) ((3-L)/4) + 8*e) (hy : U-2-3*e ≤ y) :
    (U+L)/2 ≤ 11/13+6*e ∨ (x-y)/2 ≤ 11/13+6*e :=
  PQSP.Arms.exchange U L x y e he hl hL hx hy

-- With zero error the finite inequalities for this step do not by
-- themselves yield 5/6. The following values tie the two branches.
example : ∃ U L x y : ℝ, L ≤ U ∧ L ≤ 1 ∧
    x ≤ max (1/2) ((3-L)/4) ∧ U-2 ≤ y ∧
    5/6 < (U+L)/2 ∧ 5/6 < (x-y)/2 := by
  refine ⟨11/13,11/13,7/13,-15/13,by norm_num,by norm_num,?_,by norm_num,by norm_num,by norm_num⟩
  exact le_max_of_le_right (by norm_num)

#check PQSP.Spread.penalty
#check PQSP.Spread.scales
#print axioms PQSP.Spread.penalty
#print axioms PQSP.Spread.total
#print axioms PQSP.Spread.load
#print axioms PQSP.Spread.mean_bound
#print axioms PQSP.Spread.choices
#print axioms PQSP.Spread.moment
#print axioms PQSP.Spread.scales

-- The cost of changing a total by two is four in the quadratic term,
-- whether a request uses one site or several.
example {ι : Type*} (s : Finset ι) (a : ι → ℝ) (hs : 0 < s.card) :
    (s.card : ℝ) * (∑ i ∈ s, (a i + 2 / s.card)^2) =
      (s.card : ℝ) * (∑ i ∈ s, (a i)^2) + 4 * (∑ i ∈ s, a i) + 4 := by
  convert PQSP.Spread.penalty s a 2 hs using 1
  ring

#check PQSP.Powers.row
#check PQSP.Powers.signed
#print axioms PQSP.Powers.row
#print axioms PQSP.Powers.telescope
#print axioms PQSP.Powers.drift
#print axioms PQSP.Powers.boundaries
#print axioms PQSP.Powers.scale
#print axioms PQSP.Powers.signed
#print axioms PQSP.Powers.trials

-- A tight cap comparison uses the strict lower bound on amplitude.
example (A : ℝ) (a : 1 < A) (b : A ≤ 1+50/(2:ℝ)^23) :
    ⌈73780 * A^2⌉₊ = 73781 :=
  PQSP.Powers.trials 23 A (le_refl _) a b

#check PQSP.Prices.dual
#check PQSP.Prices.five
#print axioms PQSP.Prices.dual
#print axioms PQSP.Prices.top
#print axioms PQSP.Prices.reduce
#print axioms PQSP.Prices.formula
#print axioms PQSP.Prices.fifteen
#print axioms PQSP.Prices.thirteen
#print axioms PQSP.Prices.five

-- The lower comparison needs the atom at six, not just the total
-- probability of an integer sum. The weaker inequality can be negative.
example : (1-(3/8 : ℝ))/8 - (3/8)/4 < 0 := by norm_num
example : ⌈73780 * (3758112881/(3758096384:ℝ))^2⌉₊ = 73781 :=
  PQSP.Prices.fifteen _ (by norm_num) (le_refl _)

#print axioms PQSP.Bands.move
#print axioms PQSP.Bands.penalty
#print axioms PQSP.Bands.telescope
#print axioms PQSP.Bands.depth
#print axioms PQSP.Bands.cut
#print axioms PQSP.Bands.large
#print axioms PQSP.Bands.distinct
#print axioms PQSP.Bands.first
#print axioms PQSP.Bands.shallow
#print axioms PQSP.Bands.second
#print axioms PQSP.Bands.range_bound

#check PQSP.Orbit.squeeze
#print axioms PQSP.Orbit.step
#print axioms PQSP.Orbit.cover
#print axioms PQSP.Orbit.pack
#print axioms PQSP.Orbit.shift
#print axioms PQSP.Orbit.squeeze
#print axioms PQSP.Orbit.cubic

#check PQSP.Mismatch.project
#print axioms PQSP.Mismatch.positive_drop
#print axioms PQSP.Mismatch.contact
#print axioms PQSP.Mismatch.sector
#print axioms PQSP.Mismatch.repair
#print axioms PQSP.Mismatch.adjacent
#print axioms PQSP.Mismatch.test
#print axioms PQSP.Mismatch.project
#print axioms PQSP.Mismatch.block
#print axioms PQSP.Mismatch.final_interval
#print axioms PQSP.Mismatch.transition
#print axioms PQSP.Mesh.move
#print axioms PQSP.Mesh.path
#print axioms PQSP.Mesh.width
#print axioms PQSP.Mesh.cut
#print axioms PQSP.Mesh.crossing
#print axioms PQSP.Mesh.fold
#print axioms PQSP.Mesh.odd_bound
#print axioms PQSP.Mesh.word_dual
#print axioms PQSP.Mesh.singleton
#print axioms PQSP.Mesh.unit
#print axioms PQSP.Mesh.preserve
#print axioms PQSP.Mesh.tuple
#print axioms PQSP.Mesh.counts
#print axioms PQSP.Mesh.centered
#print axioms PQSP.Wave.damp
#print axioms PQSP.Wave.average
#print axioms PQSP.Wave.reflected
#print axioms PQSP.Wave.three
#print axioms PQSP.Wave.fee
#print axioms PQSP.Wave.symmetry
#print axioms PQSP.Wave.no_triangle
#print axioms PQSP.Wave.half
#print axioms PQSP.Wave.band
#print axioms PQSP.Wave.contrast
#print axioms PQSP.Wave.mixture

#check PQSP.Packets.feasible
#print axioms PQSP.Packets.feasible
#check PQSP.Packets.ordered
#print axioms PQSP.Packets.ordered
#check PQSP.Packets.spread
#print axioms PQSP.Packets.spread
#check PQSP.Packets.gain
#print axioms PQSP.Packets.gain
#check PQSP.Packets.separate
#print axioms PQSP.Packets.separate
#check PQSP.Packets.secant
#print axioms PQSP.Packets.secant
#check PQSP.Packets.deficit
#print axioms PQSP.Packets.deficit
#check PQSP.Packets.choose
#print axioms PQSP.Packets.choose
#check PQSP.Packets.singletons
#print axioms PQSP.Packets.singletons

#check PQSP.Lines.nearest
#print axioms PQSP.Lines.nearest
#check PQSP.Lines.directed
#print axioms PQSP.Lines.directed
#check PQSP.Lines.slab
#print axioms PQSP.Lines.slab
#check PQSP.Lines.first_jump
#print axioms PQSP.Lines.first_jump
#check PQSP.Lines.diagonal
#print axioms PQSP.Lines.diagonal
#check PQSP.Lines.second_jump
#print axioms PQSP.Lines.second_jump
#check PQSP.Lines.halves
#print axioms PQSP.Lines.halves
#check PQSP.Lines.base
#print axioms PQSP.Lines.base
#check PQSP.Lines.ray
#print axioms PQSP.Lines.ray
#check PQSP.Lines.balance
#print axioms PQSP.Lines.balance
#check PQSP.Lines.parabola
#print axioms PQSP.Lines.parabola
#check PQSP.Lines.intersection
#print axioms PQSP.Lines.intersection
#check PQSP.Lines.large_norm
#print axioms PQSP.Lines.large_norm

#check PQSP.Angles.chord_algebra
#print axioms PQSP.Angles.chord_algebra
#check PQSP.Angles.chord_log
#print axioms PQSP.Angles.chord_log
#check PQSP.Angles.mass_order
#print axioms PQSP.Angles.mass_order
#check PQSP.Angles.outer_deficit
#print axioms PQSP.Angles.outer_deficit
#check PQSP.Angles.gap
#print axioms PQSP.Angles.gap
#check PQSP.Angles.middle
#print axioms PQSP.Angles.middle
#check PQSP.Angles.collision
#print axioms PQSP.Angles.collision
#check PQSP.Angles.choose_bit
#print axioms PQSP.Angles.choose_bit
#check PQSP.Angles.choose_step
#print axioms PQSP.Angles.choose_step
#check PQSP.Angles.zero_annulus
#print axioms PQSP.Angles.zero_annulus
#check PQSP.Angles.log_budget
#print axioms PQSP.Angles.log_budget
#check PQSP.Angles.excursion
#print axioms PQSP.Angles.excursion
#check PQSP.Angles.range_bound
#print axioms PQSP.Angles.range_bound

#check PQSP.Lift.denom_pos
#print axioms PQSP.Lift.denom_pos
#check PQSP.Lift.vertical_pos
#print axioms PQSP.Lift.vertical_pos
#check PQSP.Lift.disk
#print axioms PQSP.Lift.disk
#check PQSP.Lift.vert_deriv
#print axioms PQSP.Lift.vert_deriv
#check PQSP.Lift.horiz_deriv
#print axioms PQSP.Lift.horiz_deriv
#check PQSP.Lift.gain
#print axioms PQSP.Lift.gain
#check PQSP.Lift.budget_deriv
#print axioms PQSP.Lift.budget_deriv
#check PQSP.Lift.budget_monotone
#print axioms PQSP.Lift.budget_monotone
#check PQSP.Lift.circle
#print axioms PQSP.Lift.circle
#check PQSP.Lift.chord
#print axioms PQSP.Lift.chord
#check PQSP.Lift.paired_quadratic
#print axioms PQSP.Lift.paired_quadratic
#check PQSP.Lift.estimate_end
#print axioms PQSP.Lift.estimate_end
#check PQSP.Lift.mean_bound
#print axioms PQSP.Lift.mean_bound
#check PQSP.Lift.split_witness
#print axioms PQSP.Lift.split_witness
#check PQSP.Lift.exchange
#print axioms PQSP.Lift.exchange

#check PQSP.Heat.threshold
#print axioms PQSP.Heat.threshold
#check PQSP.Heat.side_pos
#print axioms PQSP.Heat.side_pos
#check PQSP.Heat.row_pos
#print axioms PQSP.Heat.row_pos
#check PQSP.Heat.flip
#print axioms PQSP.Heat.flip
#check PQSP.Heat.right_bound
#print axioms PQSP.Heat.right_bound
#check PQSP.Heat.peak_correct
#print axioms PQSP.Heat.peak_correct
#check PQSP.Heat.gain_pos
#print axioms PQSP.Heat.gain_pos
#check PQSP.Heat.ratio
#print axioms PQSP.Heat.ratio
#check PQSP.Heat.product_identity
#print axioms PQSP.Heat.product_identity
#check PQSP.Heat.full
#print axioms PQSP.Heat.full
#check PQSP.Heat.exchange_rows
#print axioms PQSP.Heat.exchange_rows
#check PQSP.Heat.majority_price
#print axioms PQSP.Heat.majority_price
#check PQSP.Heat.lower
#print axioms PQSP.Heat.lower
#check PQSP.Heat.optimal
#print axioms PQSP.Heat.optimal
#check PQSP.Heat.continuous_optimum
#print axioms PQSP.Heat.continuous_optimum

#check PQSP.Circles.median_exists
#print axioms PQSP.Circles.median_exists
#check PQSP.Circles.median_slopes
#print axioms PQSP.Circles.median_slopes
#check PQSP.Circles.median_gain
#print axioms PQSP.Circles.median_gain
#check PQSP.Circles.two_poles
#print axioms PQSP.Circles.two_poles
#check PQSP.Circles.order_bound
#print axioms PQSP.Circles.order_bound
#check PQSP.Circles.pay_reference
#print axioms PQSP.Circles.pay_reference
#check PQSP.Circles.absorb_sample
#print axioms PQSP.Circles.absorb_sample
#check PQSP.Circles.outer_bound
#print axioms PQSP.Circles.outer_bound
#check PQSP.Circles.inner_bound
#print axioms PQSP.Circles.inner_bound
#check PQSP.Circles.regional_estimate
#print axioms PQSP.Circles.regional_estimate
#check PQSP.Circles.inward_flux
#print axioms PQSP.Circles.inward_flux
#check PQSP.Circles.link_charge
#print axioms PQSP.Circles.link_charge
#check PQSP.Circles.flux_sum
#print axioms PQSP.Circles.flux_sum
#check PQSP.Circles.telescope
#print axioms PQSP.Circles.telescope
#check PQSP.Circles.link_to_region
#print axioms PQSP.Circles.link_to_region
#check PQSP.Circles.separated_maxima
#print axioms PQSP.Circles.separated_maxima
#check PQSP.Circles.choose_moment
#print axioms PQSP.Circles.choose_moment
#check PQSP.Circles.vertical_groups
#print axioms PQSP.Circles.vertical_groups
#check PQSP.Circles.step_choice
#print axioms PQSP.Circles.step_choice
#check PQSP.Circles.path_range
#print axioms PQSP.Circles.path_range
#check PQSP.Circles.path_step
#print axioms PQSP.Circles.path_step
#check PQSP.Circles.weighted_shell
#print axioms PQSP.Circles.weighted_shell
#check PQSP.Circles.gap_separation
#print axioms PQSP.Circles.gap_separation
#check PQSP.Circles.gaps_disjoint
#print axioms PQSP.Circles.gaps_disjoint
#check PQSP.Circles.interpolation_variance
#print axioms PQSP.Circles.interpolation_variance
#check PQSP.Circles.amplitude_bound
#print axioms PQSP.Circles.amplitude_bound
#check PQSP.Circles.measurement_rescaling
#print axioms PQSP.Circles.measurement_rescaling

-- Exercise the quantifiers on arbitrary finite input types.
section
open PQSP.Circles Finset
variable {α : Type*}

example (s : Finset α) (hs : s.Nonempty) (x : α → ℝ) (d : ℝ) (h : |d| ≤ 1/10) :
    ∃ c ∈ s.image x, ∃ w : α → ℝ, (∀ i ∈ s, |w i| ≤ 1) ∧
     (∑ i ∈ s, w i) = s.card * d ∧
      s.card * d * c + 2/5 * ∑ i ∈ s, |x i - c| ≤ ∑ i ∈ s, w i * x i :=
  median_gain s hs x d h

example [Fintype α] [DecidableEq α] (parent : α → α) (root : α)
    (a b cost e : α → ℝ) (h : a root = 0)
    (hloc : ∀ i, a i - (∑ j ∈ kids parent root i, a j) + cost i ≤
             b i - (∑ j ∈ kids parent root i, b j) + e i) :
    ∑ i, cost i ≤ b root + ∑ i, e i :=
  telescope parent root a b cost e h hloc

example : ∀ j : ℕ, 0 ≤ path 1 (-1) j ∧ path 1 (-1) j ≤ 1 :=
  path_range 1 (-1) 1 (by decide) (by decide) (by decide) (by decide)

example (x y n u v a b e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (fx : x ≤ Real.exp u) (fy : y ≤ Real.exp v)
    (tx : 2*u ≤ 1+a) (ty : 2*v ≤ 1-b)
    (h : a-b ≤ Real.log n + e) :
    x*y ≤ Real.exp (1+(Real.log n + e)/2) :=
  amplitude_bound hx hy fx fy tx ty h
end

#check PQSP.Ratio.term_nonneg
#print axioms PQSP.Ratio.term_nonneg
#check PQSP.Ratio.end_pos
#print axioms PQSP.Ratio.end_pos
#check PQSP.Ratio.harmonic_bound
#print axioms PQSP.Ratio.harmonic_bound
#check PQSP.Ratio.log_interpolate
#print axioms PQSP.Ratio.log_interpolate
#check PQSP.Ratio.value_nonneg
#print axioms PQSP.Ratio.value_nonneg
#check PQSP.Ratio.edge_pos
#print axioms PQSP.Ratio.edge_pos
#check PQSP.Ratio.value_log
#print axioms PQSP.Ratio.value_log
#check PQSP.Ratio.peak_pos
#print axioms PQSP.Ratio.peak_pos
#check PQSP.Ratio.norm_on_interval
#print axioms PQSP.Ratio.norm_on_interval
#check PQSP.Ratio.identity
#print axioms PQSP.Ratio.identity
#check PQSP.Ratio.balance
#print axioms PQSP.Ratio.balance
#check PQSP.Ratio.ratio_pos
#print axioms PQSP.Ratio.ratio_pos
#check PQSP.Ratio.ratio_deal
#print axioms PQSP.Ratio.ratio_deal
#check PQSP.Ratio.ratio_cons
#print axioms PQSP.Ratio.ratio_cons
#check PQSP.Ratio.peak_formula
#print axioms PQSP.Ratio.peak_formula
#check PQSP.Ratio.price_formula
#print axioms PQSP.Ratio.price_formula
#check PQSP.Ratio.keep_left
#print axioms PQSP.Ratio.keep_left
#check PQSP.Ratio.keep_right
#print axioms PQSP.Ratio.keep_right
#check PQSP.Ratio.keep_stretch
#print axioms PQSP.Ratio.keep_stretch
#check PQSP.Ratio.enclosure
#print axioms PQSP.Ratio.enclosure
#check PQSP.Ratio.band_bound
#print axioms PQSP.Ratio.band_bound
#check PQSP.Ratio.certified_lower
#print axioms PQSP.Ratio.certified_lower
#check PQSP.Ratio.continuous_optimum
#print axioms PQSP.Ratio.continuous_optimum
#check PQSP.Ratio.wide_interval
#print axioms PQSP.Ratio.wide_interval
#check PQSP.Ratio.heat_pair
#print axioms PQSP.Ratio.heat_pair
#check PQSP.Ratio.two_site_exact
#print axioms PQSP.Ratio.two_site_exact
#check PQSP.Ratio.coarse_table
#print axioms PQSP.Ratio.coarse_table

-- Boundary and cardinality checks of the endpoint-ratio program.
section
open PQSP.Ratio

example (q : ℕ) (l : List Site) (L : ℝ)
    (cert : ∀ j d, table l q j = some d → L ≤ lower (ratio l) d)
    (a b : List Site) (h : Deal l a b) (hq : a.length = q) :
    L ≤ price l a b :=
  certified_lower l q L cert a b h hq

example (l a b : List Site) (h : Deal l a b) (hq : a.length = l.length/2)
    (cert : ∀ j d, table l (l.length/2) j = some d → price l a b ≤ lower (ratio l) d) :
    IsLeast (costs l) (price l a b) :=
  continuous_optimum h hq cert

example : IsLeast (costs [west 1, east (-1)]) 3 := two_site_exact

example : ∃ d, table [west 0, east 0] 1 0 = some d ∧
    lower (ratio [west 0, east 0]) d < 3 := by
  obtain ⟨d, h, u⟩ := coarse_table
  exact ⟨d,h,by rw [u]; norm_num⟩
end

#check PQSP.Probes.value_nn
#print axioms PQSP.Probes.value_nn
#check PQSP.Probes.ends
#print axioms PQSP.Probes.ends
#check PQSP.Probes.ratio_positive
#print axioms PQSP.Probes.ratio_positive
#check PQSP.Probes.product_identity
#print axioms PQSP.Probes.product_identity
#check PQSP.Probes.score_add
#print axioms PQSP.Probes.score_add
#check PQSP.Probes.score_parity
#print axioms PQSP.Probes.score_parity
#check PQSP.Probes.signed_alternative
#print axioms PQSP.Probes.signed_alternative
#check PQSP.Probes.drift_range
#print axioms PQSP.Probes.drift_range
#check PQSP.Probes.retain_range
#print axioms PQSP.Probes.retain_range
#check PQSP.Probes.retain_split
#print axioms PQSP.Probes.retain_split
#check PQSP.Probes.power_bound
#print axioms PQSP.Probes.power_bound
#check PQSP.Probes.assigned_bound
#print axioms PQSP.Probes.assigned_bound
#check PQSP.Probes.swap
#print axioms PQSP.Probes.swap
#check PQSP.Probes.cross
#print axioms PQSP.Probes.cross
#check PQSP.Probes.bound
#print axioms PQSP.Probes.bound
#check PQSP.Probes.optimum
#print axioms PQSP.Probes.optimum
#check PQSP.Probes.gate_identity
#print axioms PQSP.Probes.gate_identity
#check PQSP.Probes.gate_envelope
#print axioms PQSP.Probes.gate_envelope
#check PQSP.Probes.gate_pos
#print axioms PQSP.Probes.gate_pos
#check PQSP.Probes.gate_log
#print axioms PQSP.Probes.gate_log
#check PQSP.Probes.half_window
#print axioms PQSP.Probes.half_window
#check PQSP.Probes.paired_prices
#print axioms PQSP.Probes.paired_prices
#check PQSP.Probes.link_loss
#print axioms PQSP.Probes.link_loss
#check PQSP.Probes.half_capacity
#print axioms PQSP.Probes.half_capacity
#check PQSP.Probes.word_price
#print axioms PQSP.Probes.word_price
#check PQSP.Probes.reach
#print axioms PQSP.Probes.reach
#check PQSP.Probes.lift_offer
#print axioms PQSP.Probes.lift_offer
#check PQSP.Probes.remainder_optimum
#print axioms PQSP.Probes.remainder_optimum
#check PQSP.Probes.product_scale
#print axioms PQSP.Probes.product_scale

-- Independent type checks for interior probes and the rational envelope.
section
open PQSP.Probes
example (p : Pair) (a f g : List (Column p)) (h : Deal a f g)
    (hs : score a = 0) (hm : f.length = g.length) (hn : f.length % 2 = 1)
    (hf : ∀ t, |t| ≤ 1 → value f t ≤ value f p.right)
    (hg : ∀ t, |t| ≤ 1 → value g t ≤ value g p.left)
    (ht : ratio f ^ 5 = 4 * retain 4 5 a)
    (r s : List (Column p)) (hd : Deal a r s) (he : r.length = f.length) :
    ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧
      ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
        value f u * value g v ≤ value r x * value s y :=
  (optimum (by norm_num : (1:ℝ) ≤ 4) (by decide : (5:ℕ) ≠ 0)
    h hs hn hm hf hg ht.le).2.2 r s hd he

example (t : ℝ) (ht : 0 ≤ t) (hr : t ≤ 4/3) : gate cap t ≤ 1 :=
  gate_envelope ht (by linarith)

example : gate (5/8) 0 > 1 := by
  norm_num [gate]

example : min ((3:ℝ)/(4*6)) (4/(6*3)) ≤ 1 / max (4:ℝ) 6 :=
  paired_prices (by norm_num) (by norm_num) (by norm_num)
end

section
open PQSP.Probes

example (p : Pair) (l u v : List (Column p)) (X : ℤ → ℝ → Prop)
    (tab : Offers 4 5 l X) (h : Deal l u v)
    (hz : score l = 0) (ho : u.length % 2 = 1) (hm : u.length = v.length)
    (hp : ∀ x : ℝ, |x| ≤ 1 → value u x ≤ value u p.right)
    (hn : ∀ y : ℝ, |y| ≤ 1 → value v y ≤ value v p.left)
    (hL : FloorOK X 4 (ratio u) 5)
    (a c : List (Column p)) (hac : Deal l a c) (ha : a.length = u.length) :
    ∃ s t : ℝ, |s| ≤ 1 ∧ |t| ≤ 1 ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
          value u x * value v y ≤ value a s * value c t :=
  (remainder_optimum (by norm_num) (by norm_num) tab h hz ho hm hp hn hL).2.2 a c hac ha

example : (-3:ℤ) % 5 = 2 ∧ (-3:ℤ) / 5 = -1 := by decide
end

#check PQSP.Spacing.next_step
#print axioms PQSP.Spacing.next_step
#check PQSP.Spacing.width
#print axioms PQSP.Spacing.width
#check PQSP.Spacing.endpoint
#print axioms PQSP.Spacing.endpoint
#check PQSP.Spacing.same
#print axioms PQSP.Spacing.same
#check PQSP.Spacing.shift
#print axioms PQSP.Spacing.shift
#check PQSP.Spacing.restriction
#print axioms PQSP.Spacing.restriction
#check PQSP.Spacing.first
#print axioms PQSP.Spacing.first
#check PQSP.Spacing.strict
#print axioms PQSP.Spacing.strict
#check PQSP.Spacing.missed
#print axioms PQSP.Spacing.missed
#check PQSP.Spacing.boundary
#print axioms PQSP.Spacing.boundary
#check PQSP.Spacing.distance
#print axioms PQSP.Spacing.distance
#check PQSP.Spacing.distance_right
#print axioms PQSP.Spacing.distance_right
#check PQSP.Spacing.root_loss
#print axioms PQSP.Spacing.root_loss
#check PQSP.Spacing.price_bound
#print axioms PQSP.Spacing.price_bound

-- Independent checks on spacing in the four local prices
section
open PQSP.Spacing
example (x : ℝ)
    (hl : Miss (1/5) 1 x (4/5)) (hr : Miss (1/5) 1 (x+3/5) (4/5)) :
    False := by
  have hw : 3/5 + 3/5 - (1:ℝ) = 1/5 := by norm_num
  have hd : 2*(1-3/5:ℝ) = 4/5 := by norm_num
  rw [← hw, ← hd] at hl hr
  have hp : 0 ≤ (3/5:ℝ) := by norm_num
  have hq : (3/5:ℝ) < 1 := by norm_num
  have he := first (x := x) hp hq hp hq (by norm_num) (fun _ => hl)
    (fun _ => hl) (fun _ => hr)
  linarith [he.1]

example : Miss (1/3) 1 1 (2/3) := boundary.2

example (x : ℝ) (h : Miss (1/5) 1 x (3/5)) : False := by
  have k := width (by norm_num) h
  linarith
end

#check PQSP.Cluster.split
#print axioms PQSP.Cluster.split
#check PQSP.Cluster.identity
#print axioms PQSP.Cluster.identity
#check PQSP.Cluster.nonneg
#print axioms PQSP.Cluster.nonneg
#check PQSP.Cluster.unit
#print axioms PQSP.Cluster.unit
#check PQSP.Cluster.site_tail
#print axioms PQSP.Cluster.site_tail
#check PQSP.Cluster.left
#print axioms PQSP.Cluster.left
#check PQSP.Cluster.all_bound
#print axioms PQSP.Cluster.all_bound
#check PQSP.Cluster.right_bound
#print axioms PQSP.Cluster.right_bound
#check PQSP.Cluster.tangent
#print axioms PQSP.Cluster.tangent
#check PQSP.Cluster.taper
#print axioms PQSP.Cluster.taper
#check PQSP.Cluster.cap_bound
#print axioms PQSP.Cluster.cap_bound
#check PQSP.Cluster.disc_le
#print axioms PQSP.Cluster.disc_le
#check PQSP.Cluster.disc_exact
#print axioms PQSP.Cluster.disc_exact
#check PQSP.Cluster.disc_one
#print axioms PQSP.Cluster.disc_one
#check PQSP.Cluster.least
#print axioms PQSP.Cluster.least
#check PQSP.Cluster.optimal
#print axioms PQSP.Cluster.optimal

-- Independent checks for the midpoint cluster certificate.
section
open PQSP.Cluster

example : Sites ([2,2] : List ℝ) := by
  intro r h
  simp at h
  rw [h]
  norm_num

example : Cap ([2,2] : List ℝ) := by
  have h := Real.add_one_le_exp (1:ℝ)
  unfold Cap
  norm_num [rate]
  linarith

example (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) : x * value [2] x ≤ 1 := by
  apply cap_bound _ _ hx hy
  · intro r h
    simp at h
    rw [h]
    norm_num
  · have h := Real.add_one_le_exp (1:ℝ)
    unfold Cap
    norm_num [rate]
    linarith

example (a b u v : List ℝ) (c : ℝ)
    (h : Sites (a++b)) (hc : 1 ≤ c)
    (hl : ∀ r ∈ a, r ≤ c) (hr : ∀ r ∈ b, c ≤ r)
    (hfull : Cap (a++b)) (hb : Cap b) (ha : a.length=b.length)
    (he : (a++b).Perm (u++v)) (hu : u.length ≤ v.length+2)
    (hv : v.length ≤ u.length) :
    a.prod ≤ value u 0 * (1 * value v 1) :=
  (optimal h hc hl hr hfull hb (by omega) (by omega)).2.2.2.2.2 u v he hu hv
end
