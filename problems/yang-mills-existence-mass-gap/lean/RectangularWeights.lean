import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! In four dimensions the tree-level inverse coupling for the first
plaquette plane is the common inverse coupling times the ratio of the
complementary area to its own area. The lengths and couplings are real. -/
namespace RectangularWeights

noncomputable def weight (inverseCoupling a b c d : ℝ) : ℝ :=
  inverseCoupling * (c * d) / (a * b)

/-- Arbitrary relabeling gives the identity for all three complementary pairs. -/
theorem complementary_product (k a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    weight k a b c d * weight k c d a b = k ^ 2 := by
  unfold weight
  field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc, ne_of_gt hd]
  ring

/-- If two complementary plane couplings stay below a cap, so does
the nonnegative common inverse coupling, for every rectangular aspect ratio. -/
theorem capped_pair (k a b c d cap : ℝ) (hk : 0 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hfirst : weight k a b c d ≤ cap) (hsecond : weight k c d a b ≤ cap) :
    k ≤ cap := by
  have h₁ : 0 ≤ weight k a b c d := by unfold weight; positivity
  have h₂ : 0 ≤ weight k c d a b := by unfold weight; positivity
  have hcap := h₁.trans hfirst
  have hprod := mul_le_mul hfirst hsecond h₂ hcap
  rw [complementary_product k a b c d ha hb hc hd] at hprod
  exact (sq_le_sq₀ hk hcap).mp (by simpa only [pow_two] using hprod)

#print axioms complementary_product
#print axioms capped_pair

end RectangularWeights
