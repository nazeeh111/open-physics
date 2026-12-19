import CQC.HiddenEntropy

/-! Transfer from upper supporting planes on a disk to entropy
increments of finite ensembles. The supporting-plane property and
positivity of the denominator are the explicit analytic inputs. -/

open MeasureTheory Finset CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def M (c u v : ℝ) := f (u^2+v^2)-c*f (v^2)

structure Upper (c : ℝ) : Prop where
  pos : ∀ u v : ℝ, u^2+v^2 < 1 → 0 < M c u v
  support : ∀ x z : ℝ, 0 ≤ z → x^2+z^2 < 1 →
    ∃ a b : ℝ, b ≤ 0 ∧ ∀ u v : ℝ, u^2+v^2 < 1 →
      1/M c u v ≤ 1/M c x z + (u-x)*a + (v-z)*b

structure Ensemble (ι : Type*) [Fintype ι] (x z y : ℝ) where
  p : ι → ℝ
  u : ι → ℝ
  v : ι → ℝ
  w : ι → ℝ
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  first : ∑ i, p i*u i = x
  second : ∑ i, p i*v i = z
  third : ∑ i, p i*w i = y
  ball : ∀ i, (u i)^2+(v i)^2+(w i)^2 < 1

variable {ι : Type*} [Fintype ι] {x z y c : ℝ}

def rad (v w : ℝ) (t : UnitParam) := Real.sqrt (v^2+t.val*w^2)

theorem rad_sq (v w : ℝ) (t : UnitParam) :
    (rad v w t)^2 = v^2+t.val*w^2 := by
  have ht := t.property.1
  exact Real.sq_sqrt (by positivity)

theorem rad_dot (v w z y : ℝ) (t : UnitParam) :
    v*z+t.val*w*y ≤ rad v w t*rad z y t := by
  have hp : 0 ≤ rad v w t * rad z y t := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ha : (v*z+t.val*w*y)^2 ≤ (rad v w t * rad z y t)^2 := by
    rw [mul_pow,rad_sq,rad_sq]
    linarith only [mul_nonneg t.property.1 (sq_nonneg (v*y-w*z))]
  nlinarith only [hp,ha]

theorem rad_disk {u v w : ℝ} (h : u^2+v^2+w^2 < 1) (t : UnitParam) :
    u^2 + (rad v w t)^2 < 1 := by
  rw [rad_sq]
  linarith only [h,mul_le_of_le_one_left (sq_nonneg w) t.property.2]

variable (Q : Ensemble ι x z y)
include Q

theorem mean_ball : x^2+z^2+y^2 < 1 := by
  have he : ∃ i ∈ (univ : Finset ι), 0 < Q.p i := by
    by_contra! h
    have ha : ∑ i, Q.p i ≤ 0 := sum_nonpos h
    linarith [Q.mass]
  have h : ∀ i, 2*x*Q.u i+2*z*Q.v i+2*y*Q.w i-(x^2+z^2+y^2) < 1 := by
    intro i
    linarith only [Q.ball i,sq_nonneg (Q.u i-x),sq_nonneg (Q.v i-z),sq_nonneg (Q.w i-y)]
  have hu : (∑ i, Q.p i*(2*x*Q.u i+2*z*Q.v i+2*y*Q.w i-(x^2+z^2+y^2))) < ∑ i, Q.p i := by
    obtain ⟨i,hi,hp⟩ := he
    exact sum_lt_sum (fun j _ => mul_le_of_le_one_right (Q.pos j) (h j).le)
      ⟨i,hi,by simpa using mul_lt_mul_of_pos_left (h i) hp⟩
  simp only [mul_sub,mul_add,mul_left_comm (Q.p _) (2*x),mul_left_comm (Q.p _) (2*z),
    mul_left_comm (Q.p _) (2*y),sum_add_distrib,sum_sub_distrib,← mul_sum,
    ← sum_mul,Q.mass,Q.first,Q.second,Q.third] at hu
  linarith only [hu]

theorem rad_mean (t : UnitParam) :
    rad z y t ≤ ∑ i, Q.p i * rad (Q.v i) (Q.w i) t := by
  have hz : 0 ≤ rad z y t := Real.sqrt_nonneg _
  rcases hz.eq_or_lt with he | hp
  · rw [← he]
    exact sum_nonneg fun i _ => mul_nonneg (Q.pos i) (Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [sum_mul, ← sq,rad_sq]
  calc
    _ = ∑ i, Q.p i * (Q.v i*z+t.val*Q.w i*y) := by
      have ht : ∀ i, Q.p i * (Q.v i*z+t.val*Q.w i*y) =
          Q.p i*Q.v i*z + Q.p i*Q.w i*(t.val*y) := by intro i; ring
      simp_rw [ht]
      rw [sum_add_distrib,← sum_mul,← sum_mul,Q.second,Q.third]
      ring
    _ ≤ _ := sum_le_sum fun i _ => by
      rw [mul_assoc (Q.p i) (rad _ _ _)]
      exact mul_le_mul_of_nonneg_left (rad_dot _ _ _ _ _) (Q.pos i)

theorem average_upper (h : Upper c) (t : UnitParam) :
    ∑ i, Q.p i * (1/M c (Q.u i) (rad (Q.v i) (Q.w i) t)) ≤ 1/M c x (rad z y t) := by
  obtain ⟨a,b,hb,hh⟩ := h.support x (rad z y t) (Real.sqrt_nonneg _)
      (rad_disk (mean_ball Q) t)
  calc
    _ ≤ ∑ i, Q.p i * (1/M c x (rad z y t) + (Q.u i-x)*a +
                          (rad (Q.v i) (Q.w i) t-rad z y t)*b) :=
       sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
         (hh _ _ (rad_disk (Q.ball i) t)) (Q.pos i)
    _ ≤ _ := by
      simp only [mul_add,← mul_assoc,mul_sub,sum_add_distrib,sum_sub_distrib,
        ← sum_mul,Q.mass,Q.first]
      linarith only [mul_le_mul_of_nonpos_right (rad_mean Q t) hb]

theorem integrated_point (h : Upper c) (t : UnitParam) :
    y^2*M c x (rad z y t) ≤
      ∑ i, Q.p i*((Q.w i)^2*M c (Q.u i) (rad (Q.v i) (Q.w i) t)) := by
  let a := y*M c x (rad z y t)
  have hp := h.pos _ _ (rad_disk (mean_ball Q) t)
  have hw : ∀ i, 2*a*Q.w i-a^2*(1/M c (Q.u i) (rad (Q.v i) (Q.w i) t)) ≤
        (Q.w i)^2*M c (Q.u i) (rad (Q.v i) (Q.w i) t) := by
    intro i
    have hk := h.pos _ _ (rad_disk (Q.ball i) t)
    rw [← div_eq_mul_one_div, sub_le_comm, le_div_iff₀ hk]
    linarith only [sq_nonneg (a-Q.w i*M c (Q.u i) (rad (Q.v i) (Q.w i) t))]
  calc
    _ = 2*a*y-a^2*(1/M c x (rad z y t)) := by
      dsimp [a]
      field_simp
      ring
    _ ≤ 2*a*y-a^2*(∑ i, Q.p i * (1/M c (Q.u i) (rad (Q.v i) (Q.w i) t))) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (average_upper Q h t) (sq_nonneg _)) _
    _ = ∑ i, Q.p i*(2*a*Q.w i-a^2*(1/M c (Q.u i) (rad (Q.v i) (Q.w i) t))) := by
      simp only [mul_sub,mul_left_comm (Q.p _) (2*a),mul_left_comm (Q.p _) (a^2),
        sum_sub_distrib,← mul_sum,Q.third]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (Q.pos i)

end CQC.Hidden
