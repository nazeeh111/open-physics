import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
Logarithmic comparison for binary mixing. The assumptions on the function
B are the continuity and derivative formula of the rescaled Holevo
information. The function D is the relative entropy on a line segment.
-/
noncomputable section
namespace CQC.Flag
open Set Real

def mass (p c : ℝ) : ℝ := p + (1-p)*c
def cost (p c : ℝ) : ℝ := log (mass p c) / log p

lemma mass_bounds {p c : ℝ} (hp' : p < 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    p ≤ mass p c ∧ mass p c ≤ 1 := by
  have h := sub_nonneg.mpr hp'.le
  have a := mul_nonneg h hc
  have b := mul_le_mul_of_nonneg_left hc' h
  unfold mass
  constructor <;> linarith

lemma cost_nonneg {p c : ℝ} (hp : 0 < p) (hp' : p < 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ cost p c := by
  obtain ⟨m,n⟩ := mass_bounds hp' hc hc'
  have z := Real.log_le_log (hp.trans_le m) n
  rw [Real.log_one] at z
  exact div_nonneg_of_nonpos z (Real.log_neg hp hp').le

theorem cost_le {p c : ℝ} (hp : 0 < p) (hp' : p < 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    cost p c ≤ 1-c := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show p ∈ Ioi (0:ℝ) from hp) (show (1:ℝ) ∈ Ioi (0:ℝ) from (show (0:ℝ) < 1 by norm_num))
    (sub_nonneg.mpr hc') hc (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one] at h
  unfold cost
  rw [div_le_iff_of_neg (Real.log_neg hp hp'), mass,
    show p+(1-p)*c = (1-c)*p + c by ring]
  exact h

theorem cost_anti {p c d : ℝ} (hp : 0 < p) (hp' : p < 1) (hc : 0 ≤ c) (hcd : c ≤ d) :
    cost p d ≤ cost p c := by
  have h : 0 < mass p c :=
    add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr hp'.le) hc)
  have g : mass p c ≤ mass p d :=
    add_le_add_left (mul_le_mul_of_nonneg_left hcd (sub_nonneg.mpr hp'.le)) p
  exact div_le_div_of_nonpos_of_le (Real.log_neg hp hp').le (Real.log_le_log h g)

theorem exp_scale {D : ℝ → ℝ} (hD : ConvexOn ℝ (Ico 0 1) D) (h0 : D 0 = 0) :
    AntitoneOn (fun t : ℝ => exp t * D (exp (-t))) (Ioi 0) := by
  intro u hu v _ huv
  have hu' : 0 < u := hu
  have he : exp (u-v) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have h := hD.2
    (show exp (-u) ∈ Ico (0:ℝ) 1 from
      ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu')⟩)
    (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl, zero_lt_one⟩)
    (Real.exp_pos (u-v)).le (sub_nonneg.mpr he) (by ring)
  simp only [smul_eq_mul, h0, mul_zero, add_zero, ← Real.exp_add,
    show u-v + -u = -v by ring] at h
  dsimp
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos v).le).trans
  rw [← mul_assoc, ← Real.exp_add, show v+(u-v)=u by ring]

theorem scaled_concave {D B : ℝ → ℝ} (hD : ConvexOn ℝ (Ico 0 1) D) (h0 : D 0 = 0)
    (hc : ContinuousOn B (Ici 0))
    (hB : ∀ t : ℝ, 0 < t → HasDerivAt B (exp t * D (exp (-t))) t) :
    ConcaveOn ℝ (Ici 0) B := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici (0:ℝ)) hc
  · rw [interior_Ici]
    exact fun t ht => (hB t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro u hu v hv h
    rw [(hB u hu).deriv, (hB v hv).deriv]
    exact exp_scale hD h0 hu hv h

theorem js_comparison {p c : ℝ} (hp : 0 < p) (hp' : p < 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    {B : ℝ → ℝ} (h : ConcaveOn ℝ (Ici 0) B) (h0 : B 0 = 0) :
    (1-cost p c)*B (-log p) ≤ B (log (mass p c)-log p) := by
  have u := cost_le hp hp' hc hc'
  have a := cost_nonneg hp hp' hc hc'
  have b : 0 ≤ 1-cost p c := by linarith
  have e := h.2 (show -log p ∈ Ici (0:ℝ) from neg_nonneg.mpr (log_neg hp hp').le)
    (show (0:ℝ) ∈ Ici (0:ℝ) from (le_refl (0:ℝ))) b a (by ring)
  simp only [smul_eq_mul, h0, mul_zero, add_zero] at e
  have alg : (1-cost p c)* -log p = log (mass p c)-log p := by
    unfold cost
    have ne := (Real.log_neg hp hp').ne
    field_simp
    ring
  rwa [alg] at e

theorem sharp_limit (p c : ℝ) (hp : 0 < p) (hp' : p < 1) :
    (p * -log (mass p c))/(p * -log p) = cost p c := by
  have ne := (Real.log_neg hp hp').ne
  unfold cost
  field_simp
  ring

end CQC.Flag
