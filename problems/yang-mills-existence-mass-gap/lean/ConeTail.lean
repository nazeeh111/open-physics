import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite algebraic implications used in the two-reflection and exterior
tail argument. The spectral theorem, probability, compactness and
physical comparison hypotheses are not formalized here.
-/

namespace ConeTail

/-- A nonnegative two-point determinant implies midpoint convexity. -/
theorem midpoint (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z ^ 2 ≤ x * y) : 2 * z ≤ x + y := by
  by_contra! bad
  have hmul := mul_self_lt_mul_self (add_nonneg hx hy) bad
  nlinarith [sq_nonneg (x - y)]

/-- The spectral cone bounds the first spatial moment after time averaging. -/
theorem cone_moment (p E h c : ℝ) (hc : 0 < c)
    (hh : 0 ≤ h) (he : E * h ≤ 2) (hcone : c * p ≤ E) :
    p * h ≤ 2 / c := by
  rw [le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_right hcone hh]

/-- A strict decrease of a convex function forces a linear drop
at every earlier positive argument. -/
theorem chord_drop (a b y d s : ℝ) (h : y ≤ (1-s)*a+s*b)
    (hdec : b ≤ a-d) (hs : 0 ≤ s) : s*d ≤ a-y := by
  nlinarith [mul_le_mul_of_nonneg_left hdec hs]

/-- A zero right slope at the origin and the midpoint inequality
at the origin force a function maximal there to be constant on
the nonnegative half-line. Only the one-sided epsilon bound on the
drop is needed, with no smoothness assumption elsewhere. -/
theorem flat_halfline (f : ℝ → ℝ)
    (hmax : ∀ x : ℝ, 0 ≤ x → f x ≤ f 0)
    (hmid : ∀ x : ℝ, 0 ≤ x → 2 * f (x/2) ≤ f 0 + f x)
    (hder : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, 0 < x → x < δ → f 0 - f x ≤ ε*x)
    (x : ℝ) (hx : 0 ≤ x) : f x = f 0 := by
  rcases hx.eq_or_lt with hzero|hp
  · rw [← hzero]
  refine le_antisymm (hmax x hx) ?_
  by_contra! hlt
  let m := (f 0 - f x) / x
  have hm : 0 < m := div_pos (sub_pos.mpr hlt) hp
  have hc : ∀ n : ℕ, m * (x / 2^n) ≤ f 0 - f (x / 2^n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, div_one]
      exact le_of_eq (div_mul_cancel₀ _ hp.ne')
    | succ n ih =>
      have hn : 0 < x / 2^n := by positivity
      have hid : x / 2^(n+1) = x / 2^n / 2 := by
        rw [pow_succ]
        ring
      rw [hid]
      linarith [hmid _ hn.le]
  obtain ⟨δ,hd,hsmall⟩ := hder (m/2) (half_pos hm)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (x/δ) (show (1:ℝ) < 2 by norm_num)
  have hy : 0 < x / 2^n := by positivity
  have hy' : x / 2^n < δ := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)]
    rw [div_lt_iff₀ hd] at hn
    exact hn.trans_eq (mul_comm _ _)
  linarith [hc n, hsmall _ hy hy', mul_pos hm hy]

/-- A shell sufficiently far from zero has a uniform lower integral
of one minus the cosine, given the endpoint sine bound. -/
theorem shell_integral (R u s t : ℝ) (hu : 0 < u) (hr : 4 ≤ R*u)
    (hs : s ≤ 1) (ht : -1 ≤ t) :
    R / 2 ≤ R - (s - t) / u := by
  have h : (s - t) / u ≤ R / 2 := by
    rw [div_le_iff₀ hu]
    nlinarith
  linarith

/-- The nondecreasing minorant has a bounded growth ratio. -/
theorem minorant_step (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a ≤ min ((3/2) * a) b ∧ min ((3/2) * a) b ≤ (3/2) * a := by
  exact ⟨le_min (by linarith) hab, min_le_left _ _⟩

/-- Reciprocal recursion controls the sum of the growth minorant. -/
theorem reciprocal_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 / min ((3/2) * a) b ≤ 2/3 * (1/a) + 1/b := by
  rcases le_total ((3/2) * a) b with h|h
  · rw [min_eq_left h]
    have eq : 1 / (3/2*a) = 2/3 * (1/a) := by
      field_simp
    rw [eq]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (by positivity)

/-- Summing the preceding step leaves a factor three. -/
theorem reciprocal_budget (S L e : ℝ) (he : 0 ≤ e)
    (h : S ≤ L + 2/3 * (S-e)) : S ≤ 3*L := by linarith

/-- The contribution of a pole above the current scale. -/
theorem pole_lower (a z : ℝ) (hz : 0 < z) (ha : z ≤ a) :
    z/2 ≤ a*z/(a+z) := by
  rw [le_div_iff₀ (by linarith : 0 < a+z)]
  nlinarith [mul_le_mul_of_nonneg_left ha hz.le]

/-- Each active summand of the pole function is increasing between
its poles. -/
theorem increasing_pole (x y a : ℝ) (h : x < y) (ha : 0 < a)
    (hd : 0 < (a+x)*(a+y)) :
    a*x/(a+x) < a*y/(a+y) := by
  have hx : a+x ≠ 0 := left_ne_zero_of_mul hd.ne'
  have hy : a+y ≠ 0 := right_ne_zero_of_mul hd.ne'
  have hid : a*y/(a+y) - a*x/(a+x) = a^2*(y-x)/((a+x)*(a+y)) := by
    field_simp
    ring
  rw [← sub_pos, hid]
  exact div_pos (mul_pos (pow_pos ha _) (sub_pos.mpr h)) hd

/-- At a root of g(z)+ω² with z negative the new residue is positive. -/
theorem positive_residue (s d w g : ℝ) (hs : 0 < s) (hd : 0 < d)
    (hw : w ≠ 0) (h : g+w^2=0) :
    0 < g / ((-s)*d) := by
  apply div_pos_of_neg_of_neg
  · nlinarith [sq_pos_of_ne_zero hw]
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hd

/-- If the full exponent is zero and the normalized slice
prediction loss is arbitrarily small then the limiting rate vanishes. -/
theorem halfspace_budget (d m e h a b : ℝ)
    (hm : 0 ≤ m) (hmd : 2*m*d = e) (ha : h-d ≤ a)
    (hb : b ≤ h) : e + m*(d+b-a) ≤ 2*e := by
  nlinarith [mul_le_mul_of_nonneg_left ha hm,
             mul_le_mul_of_nonneg_left hb hm]

/-- The equal-time diagonal appears in exactly a reciprocal fraction
of the entries of a square Riemann average. -/
theorem diagonal_cost (N C err : ℝ) (hn : 0 < N)
    (h : err ≤ N*(2*C)) : err / N^2 ≤ 2*C/N := by
  rw [div_le_div_iff₀ (pow_pos hn _) hn]
  nlinarith [mul_le_mul_of_nonneg_right h hn.le]

/-- A finite collection of almost orthogonal vectors cannot fit into
too few balls at a fixed scale. This is the separation inequality. -/
theorem separation (m a b c : ℝ) (hm : 0 < m)
    (ha : m ≤ a) (hb : m ≤ b) (hc : 2*c ≤ m^2) :
    (2*(m/3))^2 < a^2+b^2-2*c := by
  nlinarith [mul_self_le_mul_self hm.le ha,
             mul_self_le_mul_self hm.le hb]

end ConeTail

#print axioms ConeTail.midpoint
#print axioms ConeTail.cone_moment
#print axioms ConeTail.chord_drop
#print axioms ConeTail.flat_halfline
#print axioms ConeTail.shell_integral
#print axioms ConeTail.minorant_step
#print axioms ConeTail.reciprocal_step
#print axioms ConeTail.reciprocal_budget
#print axioms ConeTail.pole_lower
#print axioms ConeTail.increasing_pole
#print axioms ConeTail.positive_residue
#print axioms ConeTail.halfspace_budget
#print axioms ConeTail.diagonal_cost
#print axioms ConeTail.separation
