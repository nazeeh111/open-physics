import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic, Gaussian normalization and positive-measure steps in
"Mutual information of balls in four-dimensional Wilson theory".
No assertion about the existence of the history or decay of a physical
gauge theory. The last lemma assumes the scalar moments produced by
the reflected probes and proves uniform disappearance on shrinking
intervals for a sequence of spectral measures.
-/
noncomputable section
namespace BallInformation
open Set Filter MeasureTheory
open scoped Topology

/-- The 21 diagonal and unordered off-diagonal quadratic tests. -/
theorem probe_count :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 ≤ p.2)).card = 21 := by
  decide

/-- A symmetric tensor is determined by its measurements on the
    coordinate vectors and the sums of two distinct coordinate vectors. -/
theorem polarization {ι : Type*} [LinearOrder ι] (A B : ι → ι → ℝ)
    (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (diag : ∀ i, A i i = B i i)
    (two : ∀ i j, i < j →
      A i i + A i j + A j i + A j j = B i i + B i j + B j i + B j j) :
    A = B := by
  have step : ∀ i j, i < j → A i j = B i j := by
    intro i j hij
    linarith only [two i j hij, diag i, diag j, ha i j, hb i j]
  funext i j
  rcases lt_trichotomy i j with h | h | h
  · exact step i j h
  · subst j
    exact diag i
  · rw [ha i j, hb i j, step j i h]

/-- Adding an exact symmetric linear potential, with the half-step
    correction in its quadratic primitive. -/
theorem discrete_linear_gradient (x s b : ℝ) :
    (s*(x+1)^2/2 + (b-s/2)*(x+1)) -
        (s*x^2/2 + (b-s/2)*x) = s*x+b := by ring

/-- The linear potential gives the specified flat curl in each plane. -/
theorem constant_curl (x y f : ℝ) :
    (x+1)*f/2 - x*f/2 - (-(y+1)*f/2 - (-y)*f/2) = f := by ring

/-- Reflection in the image of any self-adjoint projection preserves
    the Euclidean norm. The scalar assumption is ⟨x,Px⟩=‖Px‖². -/
theorem curl_reflection {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (proj : (∑ i ∈ s, x i*y i) = ∑ i ∈ s, (y i)^2) :
    (∑ i ∈ s, (x i-2*y i)^2) = ∑ i ∈ s, (x i)^2 := by
  calc
    _ = ∑ i ∈ s, ((x i)^2-4*(x i*y i)+4*(y i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, proj]
      ring

/-- The radial exterior derivative of the trial field, relative to its
    interior value. The partial radial projection is y. -/
theorem radial_curl (r f y : ℝ) (h : 0 < r) :
    r⁻¹^4*f + (r/2)*(-4*r⁻¹^5)*y = r⁻¹^4*(f-2*y) := by
  field_simp
  ring

/-- Matching of the exterior cross coefficient with the inner and
    outer energy bounds. -/
theorem energy_scale (π₀ r R : ℝ) (hp : 0 < π₀) (hR : 0 < R) :
    (π₀*r^2)*(1/(π₀*R^2)) = (r/R)^2 ∧
    (r^2/R^2)^2 = (r/R)^4 := by
  constructor <;> field_simp <;> ring

/-- Upper information under a binary mixture, using just the two
    chain-rule differences and the residual density bound. -/
theorem mixture_loss (δ P Q W A B h u : ℝ)
    (hd : 0 ≤ δ) (hb : 0 ≤ B)
    (p : P ≤ (1-δ)*W + δ*A + h)
    (q : (1-δ)*W + δ*B ≤ Q + h) (ha : A ≤ u) :
    P ≤ Q + 2*h + δ*u := by
  linarith only [p, q, mul_nonneg hd hb, mul_le_mul_of_nonneg_left ha hd]

/-- Taylor remainder in the small-field likelihood outside a fixed
    neighborhood. Either a large leading term or a large error is required. -/
theorem entropy_tail (x y δ : ℝ)
    (h : δ < |x+y|) (hx : |x| ≤ δ/2) : (x+y)^2 ≤ 6*y^2 := by
  have h' : |x| ≤ |y| := by linarith [abs_add_le x y]
  have h'' : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h' 2
  nlinarith [sq_nonneg (x-y), sq_nonneg y]

/-- Rate slack after multiplying the variation loss by the volume
    and the reciprocal leading mutual information. -/
theorem error_slack (ν γ : ℝ) (hn : 0 < ν) (hg : γ = ν/200) :
    20*γ-ν/8 < 0 ∧ 6*γ-ν/4 < -ν/8 ∧ 17*γ-ν < -ν/8 := by
  constructor
  · linarith
  constructor <;> linarith

/-- The variational lower bound normalized by α^4. -/
theorem score_bound (x I A B C : ℝ) (hx : 0 < x)
    (lower : x^2*A - x^4*B/2 - C*x^6 ≤ I) :
    A/x^2-B/2-C*x^2 ≤ I/x^4 := by
  rw [le_div_iff₀ (by positivity : 0 < x^4)]
  calc
    _ = x^2*A - x^4*B/2 - C*x^6 := by field_simp; ring
    _ ≤ _ := lower

/-- The joint Gaussian energy moments, including moment zero. -/
theorem gamma_eight (k : ℕ) :
    (∫ x : ℝ in Ioi 0, x^7 * Real.exp (-(((k:ℝ)+1)*x))) / 5040 =
      (1 / ((k:ℝ)+1))^8 := by
  have hg : Real.Gamma 8 = 5040 := by
    simpa only [Nat.cast_ofNat, show (7:ℝ)+1=8 by norm_num,
      show Nat.factorial 7 = 5040 by decide] using Real.Gamma_nat_eq_factorial 7
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 8) (r := (k:ℝ)+1)
    (by norm_num) (by positivity)
  have hp : ∀ x : ℝ, x ^ ((8:ℝ)-1) = x^7 := by
    intro x
    rw [show (8:ℝ)-1 = (↑(7:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hq : ∀ x : ℝ, x ^ (8:ℝ) = x^8 := by
    intro x
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast x 8
  simp_rw [hp, hq, hg] at h
  rw [h]
  ring

/-- Moments of the positive scaled spectral measure. -/
def moment (μ : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ x in Ici (0:ℝ), Real.exp (-((k:ℝ)*x)) ∂μ

theorem moment_finite (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    IntegrableOn (fun x => Real.exp (-((k:ℝ)*x))) (Ici (0:ℝ)) μ := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-((k:ℝ)*x))) :=
    (continuous_const.mul continuous_id).neg.rexp
  refine (integrable_const (μ := μ.restrict (Ici (0:ℝ))) (1:ℝ)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ici (a := (0:ℝ)))] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hx)

/-- No fixed spectral density or atom assumption is used in this bound. -/
theorem mass_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) (s : ℝ) :
    μ.real (Icc 0 s) ≤ moment μ k * Real.exp ((k:ℝ)*s) := by
  have hs : Icc (0:ℝ) s ⊆ Ici 0 := fun _ h => h.1
  have hint := moment_finite μ k
  have small : ∀ x ∈ Icc (0:ℝ) s, Real.exp (-((k:ℝ)*s)) ≤ Real.exp (-((k:ℝ)*x)) :=
    fun _ hx => Real.exp_monotone (neg_le_neg (mul_le_mul_of_nonneg_left hx.2
      (Nat.cast_nonneg _)))
  have hbound := setIntegral_mono_on (f := fun _ : ℝ => Real.exp (-((k:ℝ)*s)))
    (integrable_const (μ := μ.restrict (Icc 0 s)) _)
    (hint.mono_set hs) measurableSet_Icc small
  rw [setIntegral_const, smul_eq_mul, Real.exp_neg, ← div_eq_mul_inv] at hbound
  rw [← div_le_iff₀ (Real.exp_pos _)]
  refine hbound.trans (setIntegral_mono_set hint ?_ (Eventually.of_forall fun _ h => hs h))
  exact Eventually.of_forall fun _ => (Real.exp_pos _).le

/-- Weak convergence of the heat moments suffices for the shrinking
    interval conclusion even when the underlying spaces vary. -/
theorem shrinking (μ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (B : ℝ) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (hm : ∀ k : ℕ, Tendsto (fun j => moment (μ j) k)
      atTop (𝓝 (B/((k:ℝ)+1)^8))) :
    Tendsto (fun j => (μ j).real (Icc 0 (s j))) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  intro b hb
  obtain ⟨k, hk⟩ := exists_nat_gt (B/b)
  have h₁ : (k:ℝ) ≤ ((k:ℝ)+1)^8 := by
    have hk' : 1 ≤ (k:ℝ)+1 := by simp
    have hk'' := pow_le_pow_right₀ hk' (show 1 ≤ (8:ℕ) by decide)
    rw [pow_one] at hk''
    linarith
  have lt : B/((k:ℝ)+1)^8 < b := by
    rw [div_lt_iff₀ (by positivity : 0 < ((k:ℝ)+1)^8)]
    have h₂ := (div_lt_iff₀ hb).mp hk
    exact h₂.trans_le (by rw [mul_comm b]; exact mul_le_mul_of_nonneg_right h₁ hb.le)
  have he : Tendsto (fun j => Real.exp ((k:ℝ)*s j)) atTop (𝓝 1) := by
    simpa using (hs.const_mul (k:ℝ)).rexp
  have hlim := (hm k).mul he
  rw [mul_one] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds lt)] with j hj
  exact (mass_bound (μ j) k (s j)).trans_lt hj

#print axioms probe_count
#print axioms polarization
#print axioms discrete_linear_gradient
#print axioms constant_curl
#print axioms curl_reflection
#print axioms radial_curl
#print axioms energy_scale
#print axioms mixture_loss
#print axioms entropy_tail
#print axioms error_slack
#print axioms score_bound
#print axioms gamma_eight
#print axioms moment_finite
#print axioms mass_bound
#print axioms shrinking

end BallInformation
