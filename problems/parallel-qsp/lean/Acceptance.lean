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
