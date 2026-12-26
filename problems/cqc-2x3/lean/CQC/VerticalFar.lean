import CQC.VerticalCost

/-! Sufficient tests away from the contact. A tangent to any
nonnegative truncation is admissible, even if the tangency point
lies outside the domain of the full entropy. -/
noncomputable section
namespace CQC.Cover.Vertical
open CQC.Cover

def Minorant (s W₀ b : ℝ) :=
  ∀ v : ℝ, 0 ≤ v → s+v < 1 → W₀*v-b ≤ v*K s v

theorem true_minorant {s l : ℝ} (hs : 0 ≤ s) (hl : 0 ≤ l) (hd : s+l < 1) :
    Minorant s (W s l) (l*(W s l-K s l)) := by
  intro v hv he
  linarith only [support hs hl hv hd he]

theorem Minorant.weaken {s w b A B : ℝ} (h : Minorant s w b)
    (ha : A ≤ w) (hb : b ≤ B) : Minorant s A B := by
  intro v hv he
  exact (sub_le_sub (mul_le_mul_of_nonneg_right ha hv) hb).trans (h v hv he)

/-- A disjunction of elementary tests for a quadratic on the
interval allowed by the disk. The multiplier may be zero. -/
inductive Safe (w A U V : ℝ) : Prop
  | schur (m : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ A+m) (hv : 0 ≤ V-m*(1-w))
      (det : U^2 ≤ (A+m)*(V-m*(1-w)))
  | length (ha : 0 ≤ A) (hv : 0 ≤ V) (det : 4*U^2*(1-w) ≤ V^2)
  | endpoint (ha : 0 ≤ A) (hu : A ≤ |U|) (hv : 2 * |U| ≤ V+A)
  | constant (ha : 0 ≤ A) (hv : 2 * |U| ≤ V)

theorem Safe.lower {w A U V y : ℝ} (h : Safe w A U V) (hw : 0 ≤ w) (hy : w+y^2 ≤ 1) :
    0 ≤ A*y^2-2*U*y+V := by
  have hy' : |y| ≤ 1 := by
    have hq : |y|^2 ≤ 1^2 := by rw [sq_abs,one_pow]; linarith
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hq
  have hu : U*y ≤ |U| * |y| := by rw [← abs_mul]; exact le_abs_self _
  cases h with
  | schur m hm ha hv det => exact multiplier hy hm ha hv det
  | length ha hv det => exact physical_bound hy ha hv det
  | endpoint ha h1 h2 =>
    have e := CQC.Cover.endpoint hy' ha h1 h2
    rw [sq_abs] at e
    linarith only [hu,e]
  | constant ha h1 =>
    linarith only [hu,h1,mul_le_of_le_one_right (abs_nonneg U) hy',
      mul_nonneg ha (sq_nonneg y)]

namespace Shape
variable {S : Shape} {u y w b : ℝ}

theorem far (hh : 0 < S.h) (hz : 0 < S.Z) (hy : u^2+S.Z^2*y^2 < 1)
    (h : Minorant (u^2) w b)
    (ht : Safe (u^2) (S.h*u^2*w) (S.Z*S.T u) (S.Z^2*S.B u - S.h*u^2*b)) :
    0 ≤ S.E u y := by
  have hd : u^2 + (S.Z*y)^2 ≤ 1 := by rw [mul_pow]; exact hy.le
  have ha := ht.lower (sq_nonneg _) hd
  have he := mul_le_mul_of_nonneg_left
    (h _ (mul_nonneg (sq_nonneg S.Z) (sq_nonneg y)) hy) (mul_nonneg hh.le (sq_nonneg u))
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hz)
  rw [E,vertical]
  linarith only [ha,he]

theorem far_scaled (hh : 0 < S.h) (hz : 0 < S.Z) (hy : u^2+S.Z^2*y^2 < 1)
    (h : Minorant (u^2) w (S.Z^2*b))
    (ha : 0 ≤ S.h*u^2*w) (hv : 0 ≤ S.B u-S.h*u^2*b)
    (ht : S.T u ^ 2 ≤ S.h*u^2*w*(S.B u-S.h*u^2*b)) : 0 ≤ S.E u y := by
  have hl : w*y^2-b ≤ y^2*K (u^2) (S.Z^2*y^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz)
    linarith only [h _ (mul_nonneg (sq_nonneg S.Z) (sq_nonneg y)) hy]
  have hm := determinant ha hv ht y (-1)
  have he := mul_le_mul_of_nonneg_left hl (mul_nonneg hh.le (sq_nonneg u))
  rw [E,vertical]
  linarith only [he,hm]

end Shape
end CQC.Cover.Vertical
