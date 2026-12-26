import CQC.VerticalRecurrence

/-! Polynomial second differences at the contact. The zeroth
correction is zero. All recurrences use multiplication and addition
only, including when w = s. -/
noncomputable section
namespace CQC.Cover.Vertical

def powerSecond (s w : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => w*powerSecond s w n + ((n:ℝ)+1)*s^n

def baseSecond (s t w : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (w+t)*baseSecond s t w n + ((n:ℝ)+2)*base s t n + powerSecond s w (n+1)

theorem power_second (s w : ℝ) (n : ℕ) :
    w^(n+1)-s^(n+1) =
      (w-s)*(((n:ℝ)+1)*s^n)+(w-s)^2*powerSecond s w n := by
  induction n with
  | zero => simp [powerSecond]
  | succ n ih =>
    rw [powerSecond,Nat.cast_add,Nat.cast_one,pow_succ w (n+1),pow_succ s (n+1)]
    have he := congrArg (fun v : ℝ => w*v) ih
    dsimp only at he
    rw [pow_succ s n] at he ⊢
    linarith only [he]

theorem base_layer (s t : ℝ) (n : ℕ) :
    s*both s t (n+1) = (s+t)*(s*both s t n)+s^(n+2)+s*t^(n+1) := by
  rw [both_next,pow_succ s (n+1)]
  ring

theorem base_slope (s t : ℝ) (n : ℕ) :
    ((n:ℝ)+3)*base s t (n+1) =
      (s+t)*(((n:ℝ)+2)*base s t n) + s*both s t n +
        ((n:ℝ)+2)*s^(n+1) + t^(n+1) := by
  have h := both_product s t n
  rw [base_next] at h ⊢
  linarith only [h]

theorem base_second (s t w : ℝ) (n : ℕ) :
    w*both w t n - s*both s t n =
      (w-s)*(((n:ℝ)+2)*base s t n)+(w-s)^2*baseSecond s t w n := by
  induction n with
  | zero =>
    simp only [baseSecond,both,base_zero,Nat.cast_zero]
    ring
  | succ n ih =>
    have hp := power_second s w (n+1)
    rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1 = n+2 by ring] at hp
    rw [base_layer,base_layer,baseSecond,Nat.cast_add,Nat.cast_one,
      show (n:ℝ)+1+2 = n+3 by ring,base_slope]
    linarith only [hp,congrArg (fun v : ℝ => (w+t)*v) ih]

variable {s t w : ℝ}

theorem powerSecond_nonneg (hs : 0 ≤ s) (hw : 0 ≤ w) (n : ℕ) :
    0 ≤ powerSecond s w n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [powerSecond]; positivity

theorem baseSecond_nonneg (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 ≤ w) (n : ℕ) :
    0 ≤ baseSecond s t w n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [baseSecond]
    exact add_nonneg (add_nonneg (mul_nonneg (add_nonneg hw ht) ih)
      (mul_nonneg (by positivity) (base_nonneg hs ht n))) (powerSecond_nonneg hs hw _)

end CQC.Cover.Vertical
