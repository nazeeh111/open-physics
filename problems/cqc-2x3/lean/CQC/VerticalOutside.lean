import CQC.VerticalCoefficients
import CQC.VerticalIntegral

/-! The two integrated series. Their positive tails have a
common geometric majorant, with a single factor for each degree. -/
noncomputable section
namespace CQC.Cover.Vertical
open MeasureTheory Set Finset CQC.MomentLift CQC.Small

def kTerm (s b : ℝ) (n : ℕ) := ∫ p : UnitParam, termD (p.val*s) b n ∂law
def wTerm (s b : ℝ) (n : ℕ) := ∫ p : UnitParam, termW (p.val*s) b n ∂law

theorem continuous_inner (s b : ℝ) (n : ℕ) :
    Continuous (fun p : UnitParam => termD (p.val*s) b n) ∧
      Continuous (fun p : UnitParam => termW (p.val*s) b n) := by
  unfold termD termW coefficientD coefficientW convolution
  constructor <;> fun_prop

theorem integrable_inner (s b : ℝ) (n : ℕ) :
    Integrable (fun p : UnitParam => termD (p.val*s) b n) law ∧
    Integrable (fun p : UnitParam => termW (p.val*s) b n) law :=
  ⟨(continuous_inner s b n).1.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),
   (continuous_inner s b n).2.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)⟩

variable {s b : ℝ}

theorem inner_positive (hs : 0 ≤ s) (hb : 0 ≤ b) (n : ℕ) (p : UnitParam) :
    0 ≤ termD (p.val*s) b n ∧ 0 ≤ termW (p.val*s) b n :=
  let ha := coefficient_pos (mul_nonneg p.property.1 hs) hb n
  ⟨div_nonneg ha.1 (by positivity),div_nonneg ha.2 (by positivity)⟩

theorem outer_series (hs : 0 ≤ s) (hb : 0 ≤ b) (hd : s+b < 1) :
    HasSum (kTerm s b) (K s b) ∧ HasSum (wTerm s b) (W s b) := by
  constructor
  · exact average_series (F := fun n p => termD (p.val*s) b n)
      (fun n => (continuous_inner s b n).1) (fun n p => (inner_positive hs hb n p).1)
      (D_int hs hb hd) (fun p => series_D (mul_nonneg p.property.1 hs) hb (inside hs hd p))
  exact average_series (F := fun n p => termW (p.val*s) b n)
    (fun n => (continuous_inner s b n).2) (fun n p => (inner_positive hs hb n p).2)
    (rate_int hs hb hd) (fun p => series_W (mul_nonneg p.property.1 hs) hb (inside hs hd p))

theorem outer_positive (hs : 0 ≤ s) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ kTerm s b n ∧ 0 ≤ wTerm s b n := by
  exact ⟨integral_nonneg (fun p => (inner_positive hs hb n p).1),
    integral_nonneg (fun p => (inner_positive hs hb n p).2)⟩

theorem majorant (hs : 0 ≤ s) (hb : 0 ≤ b) (n : ℕ) :
    kTerm s b n ≤ (s+b)^n ∧ wTerm s b n ≤ (s+b)^n := by
  have h (p : UnitParam) : (p.val*s+b)^n ≤ (s+b)^n :=
    pow_le_pow_left₀ (add_nonneg (mul_nonneg p.property.1 hs) hb)
      (add_le_add (mul_le_of_le_one_left hs p.property.2) le_rfl) n
  have u (p : UnitParam) := coefficient_le (mul_nonneg p.property.1 hs) hb n
  obtain ⟨a,d⟩ := integrable_inner s b n
  have h₁ := integral_mono a (integrable_const ((s+b)^n)) (fun p => (u p).1.trans (h p))
  have h₂ := integral_mono d (integrable_const ((s+b)^n)) (fun p => (u p).2.trans (h p))
  simpa [kTerm,wTerm] using And.intro h₁ h₂

end CQC.Cover.Vertical
