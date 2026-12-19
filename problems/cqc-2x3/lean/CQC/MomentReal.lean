import CQC.MomentIntegral
import CQC.MomentEntropy

/-! Identification of the mixture with the entropy difference B₀,
including the axes, and the real scalar lemma for a finite law. -/

open MeasureTheory
noncomputable section
namespace CQC.MomentLift

def B₀ (u v : ℝ) := 2*(g (Real.sqrt (u^2+v^2))-g u-g v)-u^2*(H v-1)

theorem unit_integral (f : ℝ → ℝ) :
    (∫ a : UnitParam, f a.val ∂law) = ∫ t in (0:ℝ)..1, f t := by
  have h : (∫ a : UnitParam, f a.val ∂law) = ∫ t in Set.Icc (0:ℝ) 1, f t :=
    integral_subtype_comap measurableSet_Icc f
  rw [h,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one]

theorem expand_integrand (u v : ℝ) (s t : UnitParam) :
    moment u v ^ 2 * integrand u v (s,t) =
    rational (s.val*(t.val^2*u^2)) (t.val^2*v^2)*(t.val^2*u^2)/t.val^2 := by
  have h : ∀ a b : ℝ, rational a b = a*b/kernel a b := by
    intro a b
    unfold rational kernel
    rw [div_div_eq_mul_div]
  rw [h]
  unfold moment integrand factor K rpar spar
  dsimp only
  rw [mul_assoc s.val (t.val^2) (u^2)]
  by_cases ht : t.val = 0
  · simp [ht]
  have hr : ∀ k : ℝ, (u^2*v)^2*(t.val^4*s.val/k) =
      s.val*(t.val^2*u^2)*(t.val^2*v^2)/k*(t.val^2*u^2)/t.val^2 := by
    intro k
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_right_comm]
    apply congrArg (fun x : ℝ => x / k)
    rw [eq_div_iff (pow_ne_zero 2 ht)]
    ring
  exact hr _

def layer (u v t : ℝ) := primitive (t^2*v^2) (t^2*u^2)/t^2

theorem slice {u v : ℝ} (h : u^2+v^2 < 1) (t : UnitParam) :
    (∫ s, moment u v ^ 2 * integrand u v (s,t) ∂law) = layer u v t.val := by
  have hp : t.val^2 ≤ 1 := by simpa using pow_le_pow_left₀ t.property.1 t.property.2 2
  have hc : t.val^2*u^2+t.val^2*v^2 < 1 := (disk hp hp).trans_lt h
  have he := inner_integral (by positivity) (by positivity) hc
  simp_rw [expand_integrand]
  rw [integral_div,unit_integral
    (fun s => rational (s*(t.val^2*u^2)) (t.val^2*v^2)*(t.val^2*u^2)),he]
  rfl

theorem real_integral {u v : ℝ} (h : u^2+v^2 < 1) :
    realTerm (law.prod law) u v = ∫ t in (0:ℝ)..1, layer u v t := by
  unfold realTerm average
  rw [← integral_const_mul, integral_prod_symm _
    ((integrable_kernel (law.prod law) h).const_mul _)]
  simp_rw [slice h]
  exact unit_integral (layer u v)

theorem separate {u v t : ℝ} (h : u^2+v^2 < 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    layer u v t = density (Real.sqrt (u^2+v^2)) t-density u t-density v t -
      u^2*(1/(1-t^2*v^2)-1) := by
  have hv := scaled_sq (by linarith [sq_nonneg u] : v^2 < 1) ht
  rw [mul_pow] at hv
  have hb : 1-t^2*v^2 ≠ 0 := by linarith
  unfold layer primitive density circ
  rw [Real.sq_sqrt (by positivity : 0 ≤ u^2+v^2),
      show 1-t^2*(u^2+v^2) = 1-t^2*u^2-t^2*v^2 by ring]
  by_cases hn : t = 0
  · simp [hn]
  field_simp
  ring

theorem identify {u v : ℝ} (h : u^2+v^2 < 1) :
    realTerm (law.prod law) u v = B₀ u v := by
  have hr : (Real.sqrt (u^2+v^2))^2 < 1 := by
    rwa [Real.sq_sqrt (by positivity : 0 ≤ u^2+v^2)]
  have hu : u^2 < 1 := by linarith [sq_nonneg v]
  have hv : v^2 < 1 := by linarith [sq_nonneg u]
  have h₁ := (density_integrable hr).sub (density_integrable hu)
  have h₂ := (denom_integrable hv).sub
    (intervalIntegrable_const : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 1)
  rw [real_integral h]
  calc
    _ = ∫ t in (0:ℝ)..1, density (Real.sqrt (u^2+v^2)) t-density u t-density v t -
          u^2*(1/(1-t^2*v^2)-1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact separate h ht
    _ = _ := by
      rw [intervalIntegral.integral_sub (h₁.sub (density_integrable hv)) (h₂.const_mul _),
        intervalIntegral.integral_sub h₁ (density_integrable hv),
        intervalIntegral.integral_sub (density_integrable hr) (density_integrable hu),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (denom_integrable hv) intervalIntegrable_const,
        integral_entropy hr,integral_entropy hu, integral_entropy hv,integral_H hv]
      simp [B₀]
      ring

theorem real_scalar {ι : Type*} [Fintype ι] {x z : ℝ} (Q : BiasSum.Table ι x z)
    (h : ∀ i, Q.u i ^ 2 + Q.v i ^ 2 < 1)
    (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) :
    x^2/5 ≤ gamma x z ∧ gamma x z ≤ 87/10000 ∧
    2*gamma x z*z*Q.gap moment ≤ Q.gap B₀ := by
  have he : Q.gap (realTerm (law.prod law)) = Q.gap B₀ := by
    unfold BiasSum.Table.gap
    rw [identify (by linarith : x^2+z^2 < 1)]
    exact congrArg (fun a => a-B₀ x z) (Finset.sum_congr rfl (fun i _ =>
      congrArg (fun a => Q.w i*a) (identify (h i))))
  rw [← he]
  exact uniform Q h hx hz

end CQC.MomentLift
