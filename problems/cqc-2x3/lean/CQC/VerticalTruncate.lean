import CQC.VerticalTail
import CQC.VerticalChord
import CQC.VerticalFar

/-! The finite tangent test, before any rounding. The disk hypothesis
is imposed only on the evaluation point. -/
noncomputable section
namespace CQC.Cover.Vertical
open MeasureTheory Finset CQC.MomentLift

variable {a b s v : ℝ}

theorem coefficient_identity (a b : ℝ) (n : ℕ) :
    b*coefficientD a b n = (a+b)^(n+1) - a^(n+1) - c*b^(n+1) := by
  have he := geom_sum₂_mul a (a+b) (n+1)
  rw [coefficientD,convolution,pow_succ b]
  change (∑ i ∈ range (n+1), a^i*(a+b)^(n-i))*(a-(a+b)) =
    a^(n+1)-(a+b)^(n+1) at he
  linarith only [he]

theorem term_support (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) (n : ℕ) :
    b*termD a b n+(v-b)*termW a b n ≤ v*termD a v n := by
  simp only [termD,termW,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [coefficient_identity,coefficient_identity,coefficientW]
  linarith only [power_support ha hb hv n]

theorem integrated_support (hs : 0 ≤ s) (hb : 0 ≤ b) (hv : 0 ≤ v) (n : ℕ) :
    b*kTerm s b n+(v-b)*wTerm s b n ≤ v*kTerm s v n := by
  obtain ⟨h₁,h₂⟩ := integrable_inner s b n
  have h₃ := (integrable_inner s v n).1
  have he := integral_mono ((h₁.const_mul b).add (h₂.const_mul (v-b))) (h₃.const_mul v)
    (fun p => term_support (mul_nonneg p.property.1 hs) hb hv n)
  simp only [Pi.add_apply] at he
  rw [integral_add (h₁.const_mul b) (h₂.const_mul (v-b)),integral_const_mul,
    integral_const_mul,integral_const_mul] at he
  exact he

theorem finite_support (hs : 0 ≤ s) (hb : 0 ≤ b) (hv : 0 ≤ v) (n : ℕ) :
    b*partialK s b n + (v-b)*partialW s b n ≤ v*partialK s v n := by
  simp only [partialK,partialW,partialSum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => integrated_support hs hb hv i

theorem finite_minorant (hs : 0 ≤ s) (hb : 0 ≤ b) (n : ℕ) :
    Minorant s (partialW s b n) (b*(partialW s b n-partialK s b n)) := by
  intro v hv hd
  have h := (enclosures hs hv le_rfl hd n).1.1
  linarith only [finite_support hs hb hv n,mul_le_mul_of_nonneg_left h hv]

end CQC.Cover.Vertical
