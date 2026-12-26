import CQC.VerticalContact
import CQC.VerticalDivided

/-! The near test expressed by polynomial lower bounds and an
enclosure of the mixed slope. The contact x = u and its reflection
x = -u require no separate derivative hypothesis. -/
noncomputable section
namespace CQC.Cover.Vertical

theorem lift_square {a f x : ℝ} (h : a^2*f ≤ x) (h₀ : a = 0 → x = 0) :
    ∃ g, f ≤ g ∧ x = a^2*g := by
  by_cases ha : a = 0
  · exact ⟨f,le_rfl,by rw [h₀ ha,ha]; ring⟩
  have hp := sq_pos_of_ne_zero ha
  exact ⟨x/a^2,(le_div_iff₀ hp).mpr (by rwa [mul_comm]),(mul_div_cancel₀ _ hp.ne').symm⟩

theorem W_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : s+t < 1) : 0 ≤ W s t :=
  le_trans (by norm_num : (0:ℝ) ≤ 7/100)
    ((K_positive hs ht hd).trans (W_bound hs ht hd))

namespace Shape

variable (S : Shape)

def lowerF (u : ℝ) (n : ℕ) :=
  partialSum (horizontal (S.X^2) (S.Z^2) (u^2)) n

def lowerM (u : ℝ) (n : ℕ) :=
  partialSum (deltaX (S.X^2) (S.Z^2) (u^2)) n

def validM (u r : ℝ) (n : ℕ) (m : ℝ) :=
  S.lowerM u n ≤ m ∧ m ≤ S.lowerM u n + truncError n r

def lowerL (u : ℝ) (n : ℕ) := S.curvature u (S.lowerF u n)

def gradient (u m : ℝ) := u*S.crossSlope u m+S.delta

variable {S} {u y r : ℝ}

theorem near_data (hh : 0 < S.h) (h₀ : S.X^2+S.Z^2 ≤ r)
    (h₁ : u^2+S.Z^2 ≤ r) (hd : r < 1) (n : ℕ) :
    ∃ l m, S.lowerL u n ≤ l ∧ S.validM u r n m ∧
      S.E u 1 = (u-S.X)^2*l ∧
      S.h*u^2*W (u^2) (S.Z^2)-S.T u = (u-S.X)*S.gradient u m := by
  have ha := horizontal_lower (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (h₀.trans_lt hd) (h₁.trans_lt hd) n
  obtain ⟨f,hf,he⟩ := lift_square ha (by
    intro h
    rw [sub_eq_zero.mp h]
    ring)
  obtain ⟨m,hm,hm',he'⟩ := x_slope (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) h₀ h₁ hd n
  refine ⟨S.curvature u f,m,?_,⟨hm,hm'⟩,at_one ?_,slope_at_one he'⟩
  · rw [lowerL,curvature,curvature]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hf (sq_nonneg _))) hh.le) le_rfl
  linarith only [he]

theorem truncated_near (hh : 0 < S.h) (hz : 0 < S.Z) (h₀ : S.X^2+S.Z^2 ≤ r)
    (h₁ : u^2+S.Z^2 ≤ r) (hd : r < 1) (hy : u^2+S.Z^2*y^2 < 1) (n : ℕ)
    (hl : 0 ≤ S.lowerL u n)
    (hm : ∀ m, S.validM u r n m → (S.gradient u m)^2 ≤
      S.lowerL u n*(S.h*u^2*W (u^2) (S.Z^2))) :
    0 ≤ S.E u y := by
  obtain ⟨l,m,he,hf,hv,hs⟩ := near_data hh h₀ h₁ hd n
  have hp := mul_nonneg (mul_nonneg hh.le (sq_nonneg u))
    (W_nonneg (sq_nonneg _) (sq_nonneg _) (h₁.trans_lt hd))
  have ht := (hm m hf).trans (mul_le_mul_of_nonneg_right he hp)
  refine pivot (r := 1) (C := S.gradient u m) hh hz ?_ hy hv ?_ (hl.trans he) ?_
  · simpa using h₁.trans_lt hd
  · simpa using hs
  simpa using ht

end Shape
end CQC.Cover.Vertical
