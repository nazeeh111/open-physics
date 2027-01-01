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
