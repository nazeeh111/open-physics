import CQC.EdgeBend

/-! Tangent support on the high-coordinate triangle, by variation on finite closed segments. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

variable {s t u v : ℝ}

def leftSlope (s t : ℝ) :=
  (av 1 s t 1 0 - c*h t - coef s t)/(s*coef s t^2)

def rightSlope (s t : ℝ) :=
  (av 1 s t 0 1 - av 1 0 t 0 1 - c*s*h₁ t)/(s*coef s t^2)

theorem linear_av (p : High s t) (X Y : ℝ) :
    av 1 s t X Y = av 1 s t 1 0 * X + av 1 s t 0 1 * Y := by
  have i := term_int 1 p.pos.le p.2.1 p.2.2 1 0
  have j := term_int 1 p.pos.le p.2.1 p.2.2 0 1
  unfold av
  rw [← integral_mul_const,← integral_mul_const,
    ← integral_add (i.mul_const _) (j.mul_const _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  simp only [term,arg,pow_one,mul_zero,mul_one,add_zero,zero_add]
  ring

theorem velocity_eq (p : High s t) (X Y : ℝ) :
    velocity s t X Y = -leftSlope s t * X - rightSlope s t * Y := by
  have hs := p.pos
  have hk := p.pos_coef
  rw [velocity,variation,linear_av p,av_scale 1,pow_one,← coef_eq hs,leftSlope,rightSlope]
  field_simp
  ring

def betweenLine (s u r : ℝ) := s + r*(u-s)

theorem line_d (s u r : ℝ) : HasDerivAt (betweenLine s u) (u-s) r := by
  simpa only [betweenLine,one_mul] using (((hasDerivAt_id' r).mul_const (u-s)).const_add s)

theorem high_between (p : High s t) (q : High u v) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    High (betweenLine s u r) (betweenLine t v r) := by
  have h0 := sub_nonneg.mpr hr.2
  have h1 := hr.1
  refine ⟨?_,?_,?_⟩ <;> unfold betweenLine
  · linarith only [mul_le_mul_of_nonneg_left p.1 h0,mul_le_mul_of_nonneg_left q.1 h1]
  · linarith only [mul_nonneg h0 p.2.1,mul_nonneg h1 q.2.1]
  rcases hr.2.eq_or_lt with e|e
  · rw [e];linarith only [q.2.2]
  linarith only [mul_lt_mul_of_pos_left p.2.2 (sub_pos.mpr e),
    mul_le_mul_of_nonneg_left q.2.2.le h1]

theorem tangent (p : High s t) (q : High u v) :
    reciprocal u v ≤ reciprocal s t - leftSlope s t*(u-s) - rightSlope s t*(v-t) := by
  let S := betweenLine s u
  let T := betweenLine t v
  let F (r : ℝ) := reciprocal (S r) (T r)
  let L (r : ℝ) := velocity (S r) (T r) (u-s) (v-t)
  let K (r : ℝ) := accel (S r) (T r) (u-s) (v-t)
  have d (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) := along_reciprocal
    (line_d s u) (line_d t v) (high_between p q hr)
  have h : F 1 ≤ F 0 + L 0 := by
    apply line_test (K := K)
    · intro r hr
      exact (d r hr).1.continuousAt.continuousWithinAt
    intro r hr
    have hr' := Ico_subset_Icc_self hr
    exact ⟨(d r hr').1,(d r hr').2,accel_nonpos (high_between p q hr') _ _⟩
  have he (a b : ℝ) : betweenLine a b 1 = b := by unfold betweenLine;ring
  have hz (a b : ℝ) : betweenLine a b 0 = a := by simp [betweenLine]
  simp only [F,L,S,T,he,hz,velocity_eq p] at h
  linarith only [h]

end CQC.Cover.Edge
