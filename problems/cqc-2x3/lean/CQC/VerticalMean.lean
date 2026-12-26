import CQC.VerticalKernel

/-! No division by a squared score is needed to define the three
scalar functions. D is the derivative of sK in the first variable.
W is a supporting slope of tK in the second. -/
noncomputable section
namespace CQC.Cover.Vertical
open MeasureTheory Set CQC.MomentLift CQC.Hidden CQC.Small

def D (a b : ℝ) := ∫ t : UnitParam, kernel (t.val^2) a b ∂law
def rate (a b : ℝ) := ∫ t : UnitParam, slope (t.val^2) a b ∂law
def K (s b : ℝ) := ∫ p : UnitParam, D (p.val*s) b ∂law
def W (s b : ℝ) := ∫ p : UnitParam, rate (p.val*s) b ∂law

variable {a b v : ℝ}

theorem mean_R (hb : 0 ≤ b) (hd : b < 1) : Mean (fun r => R r b) (f b) := by
  have ha := mean_value (u := 0) hb (by simpa using hd)
  simpa only [R,CQC.Small.Kernel.value,zero_pow (by decide : 2 ≠ 0),add_zero] using ha

theorem continuous_R (hb : 0 ≤ b) (hd : b < 1) :
    ContinuousOn (fun r => R r b) (Icc 0 1) :=
  continuousOn_const.div (by fun_prop) (fun _ hr => (den hr hb hd).ne')

theorem mean_D (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a+b < 1) :
    Mean (fun r => kernel r a b) (D a b) :=
  Mean.mk (continuousOn_id.mul (((continuous_R ha (by linarith)).mul
    (continuous_R (add_nonneg ha hb) hd)).sub
    (continuousOn_const.mul (continuous_R hb (by linarith)))))

theorem mean_rate (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a+b < 1) :
    Mean (fun r => slope r a b) (rate a b) :=
  Mean.mk (continuousOn_id.mul (((continuous_R (add_nonneg ha hb) hd).pow 2).sub
    (continuousOn_const.mul ((continuous_R hb (by linarith)).pow 2))))

theorem normalize_D (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a+b < 1) :
    b*D a b = f (a+b)-f a - c*(f b-1) := by
  have he := ((mean_R (add_nonneg ha hb) hd).sub (mean_R ha (by linarith))).sub
    (((mean_R hb (by linarith)).sub (mean_const 1)).scale c)
  have hm := (mean_D ha hb hd).scale b
  exact le_antisymm (hm.mono he (fun _ hr => (normalized hr ha hb hd).le))
    (he.mono hm (fun _ hr => (normalized hr ha hb hd).ge))

theorem tangent_D (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hd : a+b < 1) (he : a+v < 1) :
    b*D a b + (v-b)*rate a b ≤ v*D a v := by
  apply (((mean_D ha hb hd).scale b).add ((mean_rate ha hb hd).scale (v-b))).mono
    ((mean_D ha hv he).scale v)
  intro r hr
  have hh := mul_nonneg (sq_nonneg (v-b)) (next_nonneg hr ha hb hv hd he)
  linarith only [hh,exact_tangent hr ha hb hv hd he]

theorem D_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a+b < 1) : 7/100 ≤ D a b := by
  have h := (mean_one.scale (1-c)).mono (mean_D ha hb hd) (fun _ hr => kernel_gain hr ha hb hd)
  unfold c at h
  linarith only [h]

theorem rate_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a+b < 1) :
    D a b ≤ rate a b := by
  rcases hb.eq_or_lt with h0|h0
  · subst b
    apply (mean_D ha le_rfl hd).mono (mean_rate ha le_rfl hd)
    intro r _
    have he : R r 0 = 1 := by simp [R]
    simp only [kernel,slope,add_zero,he]
    exact le_of_eq (by ring)
  have h := tangent_D ha hb le_rfl hd (by linarith)
  apply le_of_mul_le_mul_left _ h0
  linarith only [h]

end CQC.Cover.Vertical
