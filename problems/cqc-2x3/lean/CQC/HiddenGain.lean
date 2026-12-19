import CQC.HiddenEnsemble

/-! Entropy comparison for an arbitrary finite law of qubit Bloch
coordinates in the open ball, from the disk support property. -/

open MeasureTheory Finset CQC.MomentLift
noncomputable section
namespace CQC.Hidden

def increment (p w : ℝ) := energy (p+w^2) - energy p

def diff (c u v w : ℝ) := increment (u^2+v^2) w - c*increment (v^2) w

def cost (c u v w : ℝ) (t : UnitParam) := w^2*M c u (rad v w t)

theorem layers (c u v w : ℝ) :
    cost c u v w = fun t =>
      Hidden.layer (u^2+v^2) (w^2) t - c*Hidden.layer (v^2) (w^2) t := by
  funext t
  unfold cost M Hidden.layer
  rw [rad_sq,← add_assoc]
  ring

theorem integrable_layer {p w : ℝ} (hp : 0 ≤ p) (h : p+w^2 < 1) :
    Integrable (Hidden.layer p (w^2)) law :=
  (cont_layer hp (sq_nonneg w) h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integrable_cost (c : ℝ) {u v w : ℝ} (h : u^2+v^2+w^2 < 1) :
    Integrable (cost c u v w) law := by
  rw [layers]
  exact (integrable_layer (by positivity) h).sub
    ((integrable_layer (sq_nonneg v) (by linarith [sq_nonneg u] : v^2+w^2 < 1)).const_mul c)

theorem integral_cost (c : ℝ) {u v w : ℝ} (h : u^2+v^2+w^2 < 1) :
    (∫ t, cost c u v w t ∂law) = diff c u v w := by
  have hv : v^2+w^2 < 1 := by linarith [sq_nonneg u]
  rw [layers,integral_sub (integrable_layer (by positivity) h)
    ((integrable_layer (sq_nonneg v) hv).const_mul c),integral_const_mul,
    integral_layer (by positivity) (sq_nonneg w) h,integral_layer (sq_nonneg v) (sq_nonneg w) hv]
  rfl

variable {ι : Type*} [Fintype ι] {x z y c : ℝ}

theorem diff_average (Q : Ensemble ι x z y) (h : Upper c) :
    diff c x z y ≤ ∑ i, Q.p i*diff c (Q.u i) (Q.v i) (Q.w i) := by
  let r : ι → UnitParam → ℝ := fun i t => Q.p i * cost c (Q.u i) (Q.v i) (Q.w i) t
  have h₁ : ∀ i ∈ univ, Integrable (r i) law :=
    fun i _ => (integrable_cost c (Q.ball i)).const_mul _
  have h₂ : ∀ t, cost c x z y t ≤ ∑ i, r i t := integrated_point Q h
  have hh := integral_mono (integrable_cost c (mean_ball Q)) (integrable_finset_sum univ h₁) h₂
  rw [integral_cost c (mean_ball Q),integral_finset_sum univ h₁] at hh
  refine le_trans hh (le_of_eq (sum_congr rfl ?_))
  intro i _
  dsimp [r]
  rw [integral_const_mul,integral_cost c (Q.ball i)]

def holevo (p s : ι → ℝ) (m : ℝ) :=
  ((∑ i, p i*energy (s i)) - energy m)/2

theorem holevo_gain (Q : Ensemble ι x z y) (h : Upper c) :
    c * (holevo Q.p (fun i => Q.v i^2+Q.w i^2) (z^2+y^2) -
         holevo Q.p (fun i => Q.v i^2) (z^2)) ≤
    holevo Q.p (fun i => Q.u i^2+Q.v i^2+Q.w i^2) (x^2+z^2+y^2) -
    holevo Q.p (fun i => Q.u i^2+Q.v i^2) (x^2+z^2) := by
  have ho := diff_average Q h
  unfold diff increment at ho
  simp only [mul_sub,mul_left_comm (Q.p _) c,sum_sub_distrib,← mul_sum] at ho
  unfold holevo
  linarith only [ho]

theorem hidden_quadratic (Q : Ensemble ι x z y) (h : Upper c) :
    y^2*(f (x^2+z^2)-c*f (z^2)) ≤
      ∑ i, Q.p i * (Q.w i^2*(f (Q.u i^2+Q.v i^2)-c*f (Q.v i^2))) := by
  have hh := integrated_point Q h (⟨0,le_rfl,zero_le_one⟩ : UnitParam)
  simpa only [M,rad_sq,zero_mul,add_zero] using hh

theorem cost_in_bits {d r a b c : ℝ} (hr : b ≤ r) (hc : c ≤ 1)
    (he : c*b ≤ a) (hl : d+r+a-b ≤ 2*Real.log 2*x) :
    (d+c*r)/(2*Real.log 2) ≤ x := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [div_le_iff₀ (by positivity : 0 < 2*Real.log 2)]
  linarith only [hl,he,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hr)]

end CQC.Hidden
