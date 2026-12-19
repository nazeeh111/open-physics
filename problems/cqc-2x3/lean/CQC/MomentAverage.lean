import CQC.MomentLift
import CQC.BiasSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The real Jensen estimate for a finite probability table and a mixture
of the reciprocal kernels. We allow any finite measure on the parameter
square. This includes the product of the two uniform probability laws. -/

open MeasureTheory Finset
noncomputable section
namespace CQC.MomentLift

variable {ι : Type*} [Fintype ι] {x z : ℝ}

def moment (u v : ℝ) := u^2*v

theorem average_K (Q : BiasSum.Table ι x z)
    {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) :
    (∑ i, Q.w i*K r s (Q.u i) (Q.v i)) ≤ K r s x z := by
  calc
    _ ≤ ∑ i, Q.w i*(K r s x z + (Q.u i-x)*m r s x z + (Q.v i-z)*m s r z x) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Q.pos i)
        rw [mul_comm _ (m r s x z),mul_comm _ (m s r z x)]
        exact support hr hr' hs hs' hx hz (Q.disk i)
    _ = _ := by
        simp only [mul_add,← mul_assoc,mul_sub,sum_add_distrib,sum_sub_distrib,
          ← sum_mul,Q.mass,Q.first,Q.second]
        ring

theorem perspective (p q : ℝ) {k : ℝ} (hk : 0 < k) :
    2*p*q-p^2*k ≤ q^2/k := by
  rw [le_div_iff₀ hk]
  linarith only [sq_nonneg (q-p*k)]

theorem kernel_moment (Q : BiasSum.Table ι x z)
    (hi : ∀ i, Q.u i ^ 2 + Q.v i ^ 2 < 1)
    {r s : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) :
    (2*moment x z * Q.gap moment + moment x z ^ 2)/K r s x z ≤
      ∑ i, Q.w i*(moment (Q.u i) (Q.v i) ^ 2/K r s (Q.u i) (Q.v i)) := by
  let p := moment x z/K r s x z
  have hk : 0 < K r s x z := positive hr hr' hs hs' (by linarith)
  let a := ∑ i, Q.w i*moment (Q.u i) (Q.v i)
  calc
    _ = 2*p*a - p^2*K r s x z := by
      unfold BiasSum.Table.gap
      dsimp [p,a]
      field_simp
      ring
    _ ≤ 2*p*a - p^2*(∑ i, Q.w i*K r s (Q.u i) (Q.v i)) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left
        (average_K Q hr hr' hs hs' hx hz) (sq_nonneg p)) _
    _ = ∑ i, Q.w i*(2*p*moment (Q.u i) (Q.v i)-p^2*K r s (Q.u i) (Q.v i)) := by
      dsimp [a]
      simp only [mul_sum,mul_sub,sum_sub_distrib,
        mul_left_comm (Q.w _) (2*p),mul_left_comm (Q.w _) (p^2)]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (perspective p _ (positive hr hr' hs hs' (hi i))) (Q.pos i)

abbrev UnitPair := Set.Icc (0:ℝ) 1 × Set.Icc (0:ℝ) 1

def rpar (a : UnitPair) : ℝ := a.1.val * a.2.val^2
def spar (a : UnitPair) : ℝ := a.2.val^2
def factor (a : UnitPair) : ℝ := a.2.val^4 * a.1.val

theorem params (a : UnitPair) :
    0 ≤ rpar a ∧ rpar a ≤ 1 ∧ 0 ≤ spar a ∧ spar a ≤ 1 ∧ 0 ≤ factor a := by
  have hs : a.2.val^2 ≤ 1 := by simpa using pow_le_pow_left₀ a.2.property.1 a.2.property.2 2
  exact ⟨mul_nonneg a.1.property.1 (sq_nonneg _),
    (mul_le_of_le_one_left (sq_nonneg _) a.1.property.2).trans hs, sq_nonneg _,hs,
    mul_nonneg (by positivity) a.1.property.1⟩

def integrand (u v : ℝ) (a : UnitPair) : ℝ :=
  factor a / K (rpar a) (spar a) u v

theorem continuous_integrand {u v : ℝ} (hu : u^2 + v^2 < 1) :
    Continuous (integrand u v) := by
  have hr : Continuous rpar := by unfold rpar; fun_prop
  have hs : Continuous spar := by unfold spar; fun_prop
  have hf : Continuous factor := by unfold factor; fun_prop
  have hp : ∀ a, 0 < K (rpar a) (spar a) u v := by
    intro a
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := params a
    exact positive h₁ h₂ h₃ h₄ hu
  apply hf.div _ (fun a => (hp a).ne')
  unfold K kernel
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro a
    have h := disk (u := u) (v := v) (params a).2.1 (params a).2.2.2.1
    linarith only [h,hu]

variable (μ : Measure UnitPair) [IsFiniteMeasure μ]

def average (u v : ℝ) := ∫ a, integrand u v a ∂μ

def realTerm (u v : ℝ) := moment u v ^ 2 * average μ u v

theorem integrable_kernel {u v : ℝ} (hu : u^2 + v^2 < 1) :
    Integrable (integrand u v) μ :=
  (continuous_integrand hu).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mixed_moment (Q : BiasSum.Table ι x z)
    (hi : ∀ i, Q.u i ^ 2 + Q.v i ^ 2 < 1)
    (hx : x^2 ≤ 1/25) (hz : z^2 ≤ 1/25) :
    2*(x^2*average μ x z)*z*Q.gap moment ≤ Q.gap (realTerm μ) := by
  let a₀ := 2*moment x z * Q.gap moment + moment x z ^ 2
  let f : ι → UnitPair → ℝ := fun i a =>
    (Q.w i * moment (Q.u i) (Q.v i) ^ 2)*integrand (Q.u i) (Q.v i) a
  have hf : ∀ i ∈ univ, Integrable (f i) μ := fun i _ =>
    (integrable_kernel μ (hi i)).const_mul _
  have h₀ : Integrable (fun a => a₀ * integrand x z a) μ :=
    (integrable_kernel μ (by linarith : x^2+z^2 < 1)).const_mul _
  have hg : ∀ a, a₀ * integrand x z a ≤ ∑ i, f i a := by
    intro a
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := params a
    have h := mul_le_mul_of_nonneg_right (kernel_moment Q hi h₁ h₂ h₃ h₄ hx hz) h₅
    rw [sum_mul] at h
    calc
      _ = (2*moment x z * Q.gap moment + moment x z ^ 2) / K (rpar a) (spar a) x z *
          factor a := by unfold integrand; dsimp [a₀]; ring
      _ ≤ _ := h
      _ = ∑ i, f i a := by
        apply sum_congr rfl
        intro i _
        dsimp [f,integrand]
        ring
  have hh := integral_mono h₀ (integrable_finset_sum univ hf) hg
  rw [integral_const_mul, integral_finset_sum univ hf] at hh
  dsimp [f,a₀] at hh
  simp only [integral_const_mul] at hh
  unfold BiasSum.Table.gap realTerm average
  unfold BiasSum.Table.gap at hh
  simp only [moment, mul_assoc] at hh ⊢
  linarith only [hh]

end CQC.MomentLift
