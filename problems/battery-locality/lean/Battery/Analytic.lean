import Battery.AnalyticOrbit
import Battery.AnalyticReflection

/-!
# The analytic implication for the battery commutator

The input is an operator-valued holomorphic function from the flag construction.
The output is the commutator bound in operator norm. Both parameter ranges are
covered, including the limit of arbitrarily small `q / √k`.
-/

open Complex Set
open scoped ComplexConjugate

namespace Battery

/-- Two-regime estimate with general disk exponent `a`, endpoint height `y` and
strip half-width `r`. The two endpoint identities link the disk and strip curves. -/
theorem analytic_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a y r : ℝ} {F G : ℂ → E} (hF : DiskBounds a F) (hG : OrbitBounds G)
    (ha : 1 ≤ a) (hy : 0 < y) (hy1 : y ≤ 1) (hr : 0 < r)
    (hp : F (I * (y : ℂ)) = G (r : ℂ))
    (hm : F (-(I * (y : ℂ))) = G (-(r : ℂ))) :
    ‖deriv G 0‖ ≤ 12 * a * y / r := by
  have hn : ‖I * (y : ℂ)‖ = y := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg hy.le]
  rcases le_total (a * y) (1 / 4) with hsmall | hlarge
  · have hdiff := hF.opposite ha (z := I * (y : ℂ)) (by rwa [hn])
    rw [hp, hm, hn] at hdiff
    exact hG.paired_deriv hr (hdiff.trans_lt (by nlinarith [mul_pos (by linarith : 0 < a) hy]))
  · have ha0 : 0 ≤ a := by linarith
    have hl : ‖G (-(r : ℂ))‖ ≤ Real.exp (2 * a * y) := by
      rw [← hm]
      have h := hF.radial ha0 (z := -(I * (y : ℂ))) (by rwa [norm_neg, hn])
      rwa [norm_neg, hn] at h
    have hu : ‖G (r : ℂ)‖ ≤ Real.exp (2 * a * y) := by
      rw [← hp]
      have h := hF.radial ha0 (z := I * (y : ℂ)) (by rwa [hn])
      rwa [hn] at h
    exact (hG.large_deriv hr (by nlinarith : 1 / 2 ≤ 2 * a * y) hl hu).trans_eq (by ring)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [CStarRing A]

/-- The analytic commutator estimate. Only one imaginary endpoint is needed, since
the other one follows from reflection and self-adjointness of the operators. -/
theorem commutator_bound_of_disk {H C : A} {a y r : ℝ} {F : ℂ → A}
    (hH : IsSelfAdjoint H) (hC : IsSelfAdjoint C) (hn : ‖C‖ ≤ 1)
    (hF : DiskBounds a F) (hs : ∀ x ∈ Ioo (0 : ℝ) 1, IsSelfAdjoint (F (x : ℂ)))
    (ha : 1 ≤ a) (hy : 0 < y) (hy1 : y < 1) (hr : 0 < r)
    (hp : F (I * (y : ℂ)) = expConj H C (r : ℂ)) :
    ‖H * C - C * H‖ ≤ 12 * a * y / r := by
  have hm : F (-(I * (y : ℂ))) = expConj H C (-(r : ℂ)) := by
    have hz : ‖-(I * (y : ℂ))‖ < 1 := by
      rw [norm_neg, norm_mul, norm_I, one_mul, Complex.norm_of_nonneg hy.le]
      exact hy1
    rw [hF.reflection hs hz, map_neg, map_mul, conj_I, conj_ofReal, neg_mul, neg_neg,
      hp, expConj_star hH hC]
  have hb := analytic_derivative_bound hF (expConj_orbit hH hn) ha hy hy1.le hr hp hm
  rwa [expConj_deriv] at hb

/-- Parameters of the battery application, with `r = t / 2` and `t = 1 / (128k)`. -/
theorem battery_commutator_bound {H C : A} {q k : ℝ} {F : ℂ → A}
    (hH : IsSelfAdjoint H) (hC : IsSelfAdjoint C) (hn : ‖C‖ ≤ 1)
    (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hF : DiskBounds (20 * q) F)
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1, IsSelfAdjoint (F (x : ℂ)))
    (hp : F (I * (↑(1 / (2 * Real.sqrt k) : ℝ) : ℂ)) =
      expConj H C (↑((1 / (128 * k)) / 2 : ℝ) : ℂ)) :
    ‖H * C - C * H‖ ≤ 30720 * q * Real.sqrt k := by
  have hk0 : 0 < k := by linarith
  have hsqrt := Real.sqrt_pos_of_pos hk0
  have hy1 : 1 / (2 * Real.sqrt k) < 1 :=
    (div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt k)).mpr
      (by linarith [Real.one_le_sqrt.mpr hk])
  refine (commutator_bound_of_disk hH hC hn hF hs (by linarith)
    (by positivity) hy1 (by positivity) hp).trans_eq ?_
  field_simp
  ring_nf
  rw [Real.sq_sqrt hk0.le]

/-- Undo the two normalizations of the generator and charger. This uses the norm
of the whole charger and the supplied positive load `g`. -/
theorem battery_ratio_bound {H C : A} {q k g : ℝ} {F : ℂ → A}
    (hH : IsSelfAdjoint H) (hC : IsSelfAdjoint C) (hn : 0 < ‖C‖)
    (hg : 0 < g) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hF : DiskBounds (20 * q) F)
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1, IsSelfAdjoint (F (x : ℂ)))
    (hp : F (I * (↑(1 / (2 * Real.sqrt k) : ℝ) : ℂ)) =
      expConj ((↑(g⁻¹) : ℂ) • H) ((↑(‖C‖⁻¹) : ℂ) • C)
        (↑((1 / (128 * k)) / 2 : ℝ) : ℂ)) :
    ‖H * C - C * H‖ / (q * g * ‖C‖) ≤ 30720 * Real.sqrt k := by
  let α := (↑(g⁻¹) : ℂ)
  let β := (↑(‖C‖⁻¹) : ℂ)
  have ha : ‖α‖ = g⁻¹ := Complex.norm_of_nonneg (by positivity)
  have hb : ‖β‖ = ‖C‖⁻¹ := Complex.norm_of_nonneg (by positivity)
  have hH' : IsSelfAdjoint (α • H) := by
    rw [isSelfAdjoint_iff, star_smul, hH.star_eq]
    simp only [α, Complex.star_def, conj_ofReal]
  have hC' : IsSelfAdjoint (β • C) := by
    rw [isSelfAdjoint_iff, star_smul, hC.star_eq]
    simp only [β, Complex.star_def, conj_ofReal]
  have hn' : ‖β • C‖ ≤ 1 := by rw [norm_smul, hb, inv_mul_cancel₀ hn.ne']
  have hcomm : (α • H) * (β • C) - (β • C) * (α • H) =
      α • β • (H * C - C * H) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm β α,
      smul_sub, smul_sub]
  have h := battery_commutator_bound hH' hC' hn' hq hk hF hs hp
  rw [hcomm, norm_smul, norm_smul, ha, hb] at h
  have hq0 : 0 < q := by linarith
  calc
    _ = g⁻¹ * (‖C‖⁻¹ * ‖H * C - C * H‖) / q := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := (div_le_iff₀ hq0).mpr (h.trans_eq (by ring))

end Battery

#print axioms Battery.analytic_derivative_bound
#print axioms Battery.commutator_bound_of_disk
#print axioms Battery.battery_commutator_bound
#print axioms Battery.battery_ratio_bound
