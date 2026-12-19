import CQC.HiddenGain

/-! A quartic perspective. The numerator may vanish, and either
denominator can be constant. No strict convexity is needed. -/

open MeasureTheory Finset CQC.MomentLift
noncomputable section
namespace CQC.Hidden

theorem quartic_support {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w y : ℝ) :
    4*y^3*w-y^4*(a+b+1) ≤ w^4/(a*b) := by
  let m := (a+b)/2
  have hm : 0 < m := by unfold m; positivity
  have hm' : a*b ≤ m^2 := by unfold m; linarith only [sq_nonneg (a-b)]
  calc
    _ = 2*y^2*(2*y*w-y^2*m)-y^4 := by unfold m; ring
    _ ≤ 2*y^2*(w^2/m)-y^4 := by
      refine sub_le_sub ?_ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*y^2)
      rw [le_div_iff₀ hm]
      linarith only [sq_nonneg (w-y*m)]
    _ ≤ w^4/m^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hm)]
      have hx : (2*y^2*(w^2/m)-y^4)*m^2 = 2*y^2*w^2*m-y^4*m^2 := by
        field_simp
        ring
      rw [hx]
      linarith only [sq_nonneg (w^2-y^2*m)]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos ha hb) hm'

variable {ι : Type*} [Fintype ι] {x z y : ℝ}

theorem quartic_average (Q : Ensemble ι x z y)
    {a b : ι → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ha' : ∑ i, Q.p i*a i ≤ A) (hb' : ∑ i, Q.p i*b i ≤ B) :
    y^4/(A*B) ≤ ∑ i, Q.p i*((Q.w i)^4/(a i*b i)) := by
  have hua : ∑ i, Q.p i*(a i/A) ≤ 1 := by
    simp only [← mul_div_assoc,← sum_div]
    exact (div_le_one hA).mpr ha'
  have hub : ∑ i, Q.p i*(b i/B) ≤ 1 := by
    simp only [← mul_div_assoc,← sum_div]
    exact (div_le_one hB).mpr hb'
  have hi : y^4 ≤ ∑ i, Q.p i*(4*y^3*Q.w i-y^4*(a i/A+b i/B+1)) := by
    simp only [mul_sub,mul_left_comm (Q.p _) (4*y^3),mul_left_comm (Q.p _) (y^4),
      mul_add,mul_one,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,Q.mass,Q.third]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hua hub) (show 0 ≤ y^4 by positivity)]
  rw [div_le_iff₀ (mul_pos hA hB),sum_mul]
  refine le_trans hi (sum_le_sum fun i _ => ?_)
  rw [mul_assoc (Q.p i) ((Q.w i)^4/(a i*b i))]
  refine mul_le_mul_of_nonneg_left (le_trans (quartic_support (div_pos (ha i) hA)
    (div_pos (hb i) hB) _ _) ?_) (Q.pos i)
  apply le_of_eq
  have h₁ := ha i
  have h₂ := hb i
  field_simp

theorem mean_sq {p u : ι → ℝ} {v : ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i, p i = 1) (hm : ∑ i, p i*u i = v) :
    v^2 ≤ ∑ i, p i*u i^2 := by
  have hh : ∑ i, p i*(2*v*u i-v^2) ≤ ∑ i, p i*u i^2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by linarith only [sq_nonneg (u i-v)]) (hp i)
  simp only [mul_sub,mul_left_comm (p _) (2*v),sum_sub_distrib,← mul_sum,← sum_mul,hm,h] at hh
  linarith only [hh]

def denom (v w r t : ℝ) := 1-r^2*(v^2+t*w^2)

theorem denom4_pos {v w r t : ℝ} (h : v^2+w^2 < 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < denom v w r t := by
  have hq := segment (sq_nonneg v) (sq_nonneg w) h ht
  have hr' : r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
  exact sub_pos.mpr ((mul_le_of_le_one_left hq.1 hr').trans_lt hq.2)

theorem denom_mean (Q : Ensemble ι x z y) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, Q.p i*denom (Q.v i) (Q.w i) r t ≤ denom z y r t := by
  have hv := mean_sq Q.pos Q.mass Q.second
  have hw := mean_sq Q.pos Q.mass Q.third
  unfold denom
  simp only [mul_sub,mul_one,mul_left_comm (Q.p _) (r^2),mul_add,
    mul_left_comm (Q.p _) t,sum_sub_distrib,sum_add_distrib,← mul_sum,Q.mass]
  simp only [← mul_add]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (add_le_add hv (mul_le_mul_of_nonneg_left hw ht)) (sq_nonneg r)) _

end CQC.Hidden
