import CQC.VerticalCertified

/-! The moving pivot test with a polynomial lower curvature and
a bounded slope error. The hypotheses are sufficient also when the
new and old vertical squares coincide. -/
noncomputable section
namespace CQC.Cover.Vertical.Shape

variable (S : Shape)

def newSquare (u d : ℝ) := S.Z^2*(S.moved u d)^2

def lowerB (u d : ℝ) (n : ℕ) :=
  partialSum (verticalSecond (u^2) (S.Z^2) (S.newSquare u d)) n

def lowerR (u d : ℝ) (n : ℕ) :=
  partialSum (deltaY (u^2) (S.Z^2) (S.newSquare u d)) n

def validR (u d r : ℝ) (n : ℕ) (q : ℝ) :=
  S.lowerR u d n ≤ q ∧ q ≤ S.lowerR u d n + truncError n r

def estimate (u d : ℝ) (n k : ℕ) (m : ℝ) :=
  S.movedValue u d (S.lowerL u n) (S.gradient u m) (S.lowerB u d k)

variable {S} {u y d r : ℝ}

theorem vertical_data (hz : 0 < S.Z)
    (h₀ : u^2+S.Z^2 ≤ r) (h₁ : u^2+S.newSquare u d ≤ r) (hd : r < 1) (n : ℕ) :
    ∃ b q, S.lowerB u d n ≤ b ∧ S.validR u d r n q ∧
      (S.moved u d)^2*K (u^2) (S.newSquare u d) - K (u^2) (S.Z^2) -
        W (u^2) (S.Z^2)*((S.moved u d)^2-1) =
        S.Z^2*((S.moved u d)^2-1)^2*b ∧
      W (u^2) (S.newSquare u d) - W (u^2) (S.Z^2) =
        S.Z^2*((S.moved u d)^2-1)*q := by
  have hv : 0 ≤ S.newSquare u d := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have ht := vertical_lower (sq_nonneg _) (sq_nonneg _) hv (h₀.trans_lt hd)
    (h₁.trans_lt hd) n
  obtain ⟨b,hb,he⟩ := lift_square ht (by intro h; rw [sub_eq_zero.mp h]; ring)
  obtain ⟨q,hq,hq',hs⟩ := y_slope (sq_nonneg _) (sq_nonneg _) hv h₀ h₁ hd n
  refine ⟨b,q,hb,⟨hq,hq'⟩,?_,?_⟩
  · apply mul_left_cancel₀ (sq_pos_of_pos hz).ne'
    unfold newSquare at he ⊢
    linarith only [he]
  rw [hs]
  unfold newSquare
  ring

theorem moved_mono (hh : 0 < S.h) {l l' b b' : ℝ} (hl : l ≤ l') (hb : b ≤ b')
    (u d m : ℝ) : S.movedValue u d l m b ≤ S.movedValue u d l' m b' := by
  unfold movedValue
  exact add_le_add (add_le_add hl le_rfl) (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))) (by positivity))

theorem truncated_shift (hh : 0 < S.h) (hz : 0 < S.Z) (h₀ : S.X^2+S.Z^2 ≤ r)
    (h₁ : u^2+S.Z^2 ≤ r) (h₂ : u^2+S.newSquare u d ≤ r) (hd : r < 1)
    (hy : u^2+S.Z^2*y^2 < 1) (n k : ℕ)
    (hl : ∀ m, S.validM u r n m → 0 ≤ S.estimate u d n k m)
    (hdet : ∀ m q, S.validM u r n m → S.validR u d r k q →
      (S.movedSlope u d (S.gradient u m) q)^2 ≤
       S.movedValue u d (S.lowerL u n) (S.gradient u m) (S.lowerB u d k) *
         (S.h*u^2*W (u^2) (S.newSquare u d))) : 0 ≤ S.E u y := by
  obtain ⟨l,m,hl',hm,hv,hs⟩ := near_data hh h₀ h₁ hd n
  obtain ⟨b,q,hb,hq,hβ,hq'⟩ := vertical_data hz h₁ h₂ hd k
  have he := moved_mono hh hl' hb u d (S.gradient u m)
  have hw := W_nonneg (sq_nonneg u) (show 0 ≤ S.newSquare u d from mul_nonneg (sq_nonneg _) (sq_nonneg _)) (h₂.trans_lt hd)
  have hp := mul_nonneg (mul_nonneg hh.le (sq_nonneg u)) hw
  exact shift_test hh hz (h₂.trans_lt hd) hy hv hs hβ hq' ((hl m hm).trans he)
    ((hdet m q hm hq).trans (mul_le_mul_of_nonneg_right he hp))

end CQC.Cover.Vertical.Shape
