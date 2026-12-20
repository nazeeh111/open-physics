import CQC.SpectralCQC

/-! The least eigenvalue of a two by two real Gram matrix, including
zero eigenvalues. No division by a probability is used here. -/

noncomputable section
namespace CQC.Ray

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Form

def val (T : Form) (s t : ℝ) := T.a*s^2 + 2*T.c*s*t + T.b*t^2
def gap (T : Form) := Real.sqrt ((T.a-T.b)^2+4*T.c^2)
def low (T : Form) := (T.a + T.b - T.gap)/2

theorem gap_sq (T : Form) :
    T.gap^2 = (T.a-T.b)^2+4*T.c^2 :=
  Real.sq_sqrt (by positivity)

theorem gap_nonneg (T : Form) : 0 ≤ T.gap := Real.sqrt_nonneg _

theorem gap_ge (T : Form) : |T.a-T.b| ≤ T.gap := by
  have h := T.gap_sq
  nlinarith only [h,T.gap_nonneg, sq_abs (T.a-T.b),sq_nonneg T.c, abs_nonneg (T.a-T.b)]

theorem low_le_first (T : Form) : T.low ≤ T.a := by
  unfold low
  linarith only [neg_le_abs (T.a-T.b),T.gap_ge]

theorem low_le_second (T : Form) : T.low ≤ T.b := by
  unfold low
  linarith only [le_abs_self (T.a-T.b),T.gap_ge]

theorem det (T : Form) : (T.a-T.low)*(T.b-T.low) = T.c^2 := by
  unfold low
  linarith only [T.gap_sq]

theorem lower (T : Form) (s t : ℝ) : T.low * (s^2+t^2) ≤ T.val s t := by
  let A := T.a-T.low
  let B := T.b-T.low
  have hA : 0 ≤ A := sub_nonneg.mpr T.low_le_first
  have hB : 0 ≤ B := sub_nonneg.mpr T.low_le_second
  have hd : A*B = T.c^2 := T.det
  have h1 : 0 ≤ A*s^2+B*t^2 := by positivity
  have h2 : (2*T.c*s*t)^2 ≤ (A*s^2+B*t^2)^2 := by
    have he : (A*s^2-B*t^2)^2 = (A*s^2+B*t^2)^2-(2*T.c*s*t)^2 := by
      linear_combination (-4*s^2*t^2)*hd
    linarith only [he,sq_nonneg (A*s^2-B*t^2)]
  have h : 0 ≤ A*s^2+B*t^2+2*T.c*s*t := by
    nlinarith only [h1,h2]
  unfold A B at h
  unfold val
  linarith only [h]

theorem le_low {T : Form} {a : ℝ}
    (h : ∀ s t : ℝ, a*(s^2+t^2) ≤ T.val s t) : a ≤ T.low := by
  by_cases h0 : T.a = T.low
  · simpa [val,← h0] using h 1 0
  have hn : 0 < T.c^2+(T.a-T.low)^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h0))
  have e : T.val T.c (T.low-T.a) = T.low*(T.c^2+(T.a-T.low)^2) := by
    unfold val
    linear_combination (T.a-T.low)*T.det
  apply le_of_mul_le_mul_right _ hn
  have hr := h T.c (T.low-T.a)
  rw [e,sub_sq_comm T.low T.a] at hr
  exact hr

theorem low_nonneg {T : Form} (h : ∀ s t : ℝ, 0 ≤ T.val s t) : 0 ≤ T.low :=
  le_low (by simpa using h)

def change (T : Form) (p q r s : ℝ) : Form where
  a := T.val p r
  b := T.val q s
  c := T.a*p*q + T.c*(p*s+q*r) + T.b*r*s

theorem change_val (T : Form) (p q r s u v : ℝ) :
    (T.change p q r s).val u v = T.val (p*u+q*v) (r*u+s*v) := by
  simp only [change,val]
  ring

def idForm : Form := ⟨1,1,0⟩

theorem id_val (u v : ℝ) : idForm.val u v = u^2+v^2 := by simp [val,idForm]

theorem cost_change (T : Form) {p q r s : ℝ}
    (h : 0 ≤ T.low) :
    (idForm.change p q r s).low * T.low ≤ (T.change p q r s).low := by
  apply le_low
  intro u v
  rw [change_val]
  have h₁ := (idForm.change p q r s).lower u v
  rw [change_val,id_val] at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ h,T.lower (p*u+q*v) (r*u+s*v)]

end Form
end CQC.Ray
