import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
The complex-analytic estimate in "From the energy density to the full vacuum gap".

The input is one glued scalar function. The Euclidean Ward law and the
construction of this function from heat evolution are separate hypotheses in
the paper. We prove the maximum-modulus step on the full, unbounded cross.
-/
noncomputable section
namespace WardStrip
open Set Complex Metric

/-- Strip joined to two exterior half-planes. -/
def cross (r D : ℝ) : Set ℂ := {z | |z.im| < r ∨ D < |z.re|}

private def offset (ρ : ℝ) (v : ℂ) : ℂ := (ρ : ℂ) / 2 * (v - v⁻¹)
private def liftRoot (ρ : ℝ) (v : ℂ) : ℂ := (ρ : ℂ) / 2 * (v + v⁻¹)

/-- The exact real-part identity on the two-sheeted surface. -/
theorem realPart (z w : ℂ) (ρ : ℝ) (h : w ^ 2 = z ^ 2 + (ρ : ℂ) ^ 2) :
    (w.re ^ 2 - z.re ^ 2) * (w.re ^ 2 + z.im ^ 2) = ρ ^ 2 * w.re ^ 2 := by
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp only [pow_two, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im] at h₁ h₂
  have h₃ : w.re * w.im = z.re * z.im := by linarith
  have h₄ : (w.re ^ 2 - w.im ^ 2) - (z.re ^ 2 - z.im ^ 2) = ρ ^ 2 := by
    nlinarith only [h₁]
  calc
    _ = ((w.re ^ 2 - w.im ^ 2) - (z.re ^ 2 - z.im ^ 2)) * w.re ^ 2 +
        (w.re * w.im) ^ 2 - (z.re * z.im) ^ 2 := by ring
    _ = _ := by rw [h₃, h₄]; ring

/-- On either lip of the cross the real part is bounded independently of r. -/
theorem lip (z w : ℂ) (r D θ : ℝ) (hr : 0 < r) (hD : 0 ≤ D) (hθ : θ ^ 2 < 1)
    (hz : z ∉ cross r D) (h : w ^ 2 = z ^ 2 + ((θ * r : ℝ) : ℂ) ^ 2) :
    w.re ≤ D / Real.sqrt (1 - θ ^ 2) := by
  have hx : |z.re| ≤ D := le_of_not_gt fun h' => hz (Or.inr h')
  have hy : r ≤ |z.im| := le_of_not_gt fun h' => hz (Or.inl h')
  have hy₂ : r ^ 2 ≤ z.im ^ 2 := by
    rw [← sq_abs z.im]
    gcongr
  have hx₂ : z.re ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs z.re]
    gcongr
  have ht : 0 < w.re ^ 2 + z.im ^ 2 := by nlinarith [sq_pos_of_pos hr, sq_nonneg w.re]
  have hdiff : w.re ^ 2 - z.re ^ 2 ≤ θ ^ 2 * w.re ^ 2 := by
    apply le_of_mul_le_mul_right _ ht
    rw [realPart z w _ h]
    calc
      _ = θ ^ 2 * w.re ^ 2 * r ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg w.re]) (by positivity)
  have hs : 0 < 1 - θ ^ 2 := sub_pos.mpr hθ
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos hs)).mpr
  apply le_of_sq_le_sq _ hD
  rw [mul_pow, Real.sq_sqrt hs.le]
  nlinarith only [hx₂, hdiff]

private theorem quad (ρ : ℝ) (v : ℂ) (hv : v ≠ 0) :
    liftRoot ρ v ^ 2 = offset ρ v ^ 2 + (ρ : ℂ) ^ 2 := by
  unfold liftRoot offset
  field_simp
  ring

private theorem outer (ρ : ℝ) (v : ℂ) (hρ : 0 < ρ) (hv : ρ + 2 ≤ ‖v‖) :
    (liftRoot ρ v).re ≤ |(offset ρ v).re| + 1 := by
  have h₁ : ‖liftRoot ρ v - offset ρ v‖ ≤ 1 := by
    rw [show liftRoot ρ v - offset ρ v = (ρ : ℂ) * v⁻¹ by unfold liftRoot offset; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, norm_inv,
        ← div_eq_mul_inv]
    exact (div_le_one (by linarith : 0 < ‖v‖)).mpr (by linarith)
  have ht := (le_abs_self _).trans ((abs_re_le_norm _).trans h₁)
  rw [sub_re] at ht
  linarith [le_abs_self (offset ρ v).re]

private theorem inner (ρ : ℝ) (v : ℂ) (hρ : 0 < ρ) (hv : ‖v‖ ≤ (ρ + 2)⁻¹) :
    (liftRoot ρ v).re ≤ |(offset ρ v).re| + 1 := by
  have h₁ : ‖liftRoot ρ v + offset ρ v‖ ≤ 1 := by
    rw [show liftRoot ρ v + offset ρ v = (ρ : ℂ) * v by unfold liftRoot offset; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    refine (mul_le_mul_of_nonneg_left hv hρ.le).trans ?_
    rw [← div_eq_mul_inv]
    exact (div_le_one (by linarith : 0 < ρ + 2)).mpr (by linarith)
  have ht := (le_abs_self _).trans ((abs_re_le_norm _).trans h₁)
  rw [add_re] at ht
  linarith [neg_le_abs (offset ρ v).re]


private def ringRegion (ρ : ℝ) : Set ℂ := {v | (ρ + 2)⁻¹ < ‖v‖ ∧ ‖v‖ < ρ + 2}

private lemma awayZero {ρ : ℝ} (hρ : 0 < ρ) {v : ℂ}
    (hv : v ∈ closure (ringRegion ρ)) : v ≠ 0 := by
  have hmin : closure (ringRegion ρ) ⊆ {u : ℂ | (ρ + 2)⁻¹ ≤ ‖u‖} :=
    closure_minimal (fun _ h => le_of_lt h.1) (isClosed_le continuous_const continuous_norm)
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < (ρ + 2)⁻¹) (hmin hv))

private lemma diffPair {ρ : ℝ} (hρ : 0 < ρ) :
    DiffContOnCl ℂ (offset ρ) (ringRegion ρ) ∧
    DiffContOnCl ℂ (liftRoot ρ) (ringRegion ρ) := by
  have hi : DiffContOnCl ℂ (fun z : ℂ => z) (ringRegion ρ) :=
    differentiable_id.diffContOnCl
  have hinv := hi.inv (fun _ h => awayZero hρ h)
  exact ⟨(hi.sub hinv).const_smul ((ρ : ℂ) / 2), (hi.add hinv).const_smul ((ρ : ℂ) / 2)⟩

private theorem boundaryBound (r D θ : ℝ) (hr : 0 < r) (hD : 0 ≤ D)
    (hθ : θ ^ 2 < 1) (hρ : 0 < θ * r) (v : ℂ)
    (hv : v ∈ frontier (ringRegion (θ * r) ∩ offset (θ * r) ⁻¹' cross r D)) :
    (liftRoot (θ * r) v).re ≤
      |(offset (θ * r) v).re| + max 1 (D / Real.sqrt (1 - θ ^ 2)) := by
  have hc : IsOpen (cross r D) :=
    (isOpen_lt continuous_im.abs continuous_const).union
      (isOpen_lt continuous_const continuous_re.abs)
  have hrng : IsOpen (ringRegion (θ * r)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hopen := ((diffPair hρ).1.1.continuousOn).isOpen_inter_preimage hrng hc
  by_cases hm : v ∈ ringRegion (θ * r)
  · have hn : offset (θ * r) v ∉ cross r D := by
      intro ha
      exact hv.2 (hopen.interior_eq.symm ▸ (show v ∈ ringRegion (θ * r) ∩
        offset (θ * r) ⁻¹' cross r D from ⟨hm,ha⟩))
    have hq := quad (θ * r) v (awayZero hρ (subset_closure hm))
    have ht := lip _ _ r D θ hr hD hθ hn hq
    exact ht.trans ((le_max_right _ _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  · have ht : (liftRoot (θ * r) v).re ≤ |(offset (θ * r) v).re| + 1 := by
      by_cases h : (θ * r + 2)⁻¹ < ‖v‖
      · exact outer _ _ hρ (le_of_not_gt fun h' => hm ⟨h,h'⟩)
      · exact inner _ _ hρ (le_of_not_gt h)
    exact ht.trans (add_le_add_left (le_max_left _ _) _)

/-- Analytic core of the factor-two Ward estimate. The bound holds for every
positive radius, without a growth assumption beyond the stated heat decay. -/
theorem estimate (r D θ μ C : ℝ) (hr : 0 < r) (hD : 0 ≤ D)
    (hθ : 0 < θ) (hθ' : θ < 1) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (F : ℂ → ℂ) (hF : DiffContOnCl ℂ F (cross r D))
    (hbound : ∀ z ∈ closure (cross r D), ‖F z‖ ≤ C * Real.exp (-μ * |z.re|)) :
    ‖F 0‖ ≤ C * Real.exp (μ * (max 1 (D / Real.sqrt (1 - θ ^ 2)) - θ * r)) := by
  let ρ := θ * r
  let K := max 1 (D / Real.sqrt (1 - θ ^ 2))
  have hρ : 0 < ρ := mul_pos hθ hr
  have ht : θ ^ 2 < 1 := by nlinarith
  let V := ringRegion ρ ∩ offset ρ ⁻¹' cross r D
  have hv : V ⊆ ringRegion ρ := inter_subset_left
  have hmap : MapsTo (offset ρ) V (cross r D) := fun _ h => h.2
  have hz := (diffPair hρ).1.mono hv
  have hw := (diffPair hρ).2.mono hv
  have hcomp := hF.comp hz hmap
  let G := fun v => F (offset ρ v) * cexp (↑μ * liftRoot ρ v)
  have hg : DiffContOnCl ℂ G V :=
    ⟨hcomp.1.mul ((differentiableOn_const (μ : ℂ)).mul hw.1).cexp,
     hcomp.2.mul (continuousOn_const.mul hw.2).cexp⟩
  have hb : Bornology.IsBounded V := by
    refine (isBounded_ball (x := (0 : ℂ)) (r := ρ + 2)).subset ?_
    intro v h
    rw [mem_ball, dist_zero_right]
    exact h.1.2
  have hfront (v : ℂ) (h : v ∈ frontier V) : ‖G v‖ ≤ C * Real.exp (μ * K) := by
    have he := hbound _ (hmap.closure_of_continuousOn hz.2 (frontier_subset_closure h))
    have ha : (liftRoot ρ v).re ≤ |(offset ρ v).re| + K :=
      boundaryBound r D θ hr hD ht hρ _ h
    dsimp only [G]
    rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left ha hμ]
  have hOne : (1 : ℂ) ∈ V := by
    constructor
    · change (ρ + 2)⁻¹ < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < ρ + 2
      rw [norm_one]
      exact ⟨inv_lt_one_of_one_lt₀ (by linarith), by linarith⟩
    · left
      simpa [offset] using hr
  have hi := Complex.norm_le_of_forall_mem_frontier_norm_le hb hg hfront (subset_closure hOne)
  have he : liftRoot ρ 1 = (ρ : ℂ) := by unfold liftRoot; rw [inv_one]; ring
  dsimp only [G] at hi
  rw [norm_mul, he, show offset ρ 1 = 0 by simp [offset], Complex.norm_exp, mul_re,
    ofReal_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hi
  apply le_of_mul_le_mul_right _ (Real.exp_pos (μ * ρ))
  rw [mul_assoc, ← Real.exp_add]
  change ‖F 0‖ * Real.exp (μ * ρ) ≤ C * Real.exp (μ * (K - ρ) + μ * ρ)
  rw [show μ * (K - ρ) + μ * ρ = μ * K by ring]
  exact hi

#print axioms realPart
#print axioms lip
#print axioms estimate
end WardStrip
