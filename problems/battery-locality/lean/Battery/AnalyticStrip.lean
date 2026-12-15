import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Data.Complex.ExponentialBounds

/-!
# A strip estimate from paired boundary values

For an entire function with isometric vertical translations, the difference between
opposite edges of a vertical strip controls its derivative at the centre. We scalarize
with a norming functional and reflect across the imaginary axis. The resulting
holomorphic function has bounded real part by three lines applied to its exponential.
A half-plane to disk map and Schwarz's lemma give the derivative estimate.
-/

open Metric Set Filter Complex
open Complex.HadamardThreeLines
open scoped ComplexConjugate Topology

namespace Battery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The invariances needed from a conjugation orbit, stated only for norms. -/
structure OrbitBounds (G : ℂ → E) : Prop where
  entire : Differentiable ℂ G
  base : ‖G 0‖ ≤ 1
  vertical : ∀ z, ‖G z‖ = ‖G (z.re : ℂ)‖
  paired : ∀ z, ‖G z - G (-conj z)‖ = ‖G (z.re : ℂ) - G (-(z.re : ℂ))‖

/-- Three lines, parameterized by upper bounds on the logarithms of the norms. -/
theorem strip_exp_bound {G : ℂ → E} (hd : Differentiable ℂ G)
    {l u a b M : ℝ} (hlu : l < u)
    (hM : ∀ z : ℂ, l ≤ z.re → z.re ≤ u → ‖G z‖ ≤ M)
    (hl : ∀ z : ℂ, z.re = l → ‖G z‖ ≤ Real.exp a)
    (hu : ∀ z : ℂ, z.re = u → ‖G z‖ ≤ Real.exp b)
    {z : ℂ} (hzl : l ≤ z.re) (hzu : z.re ≤ u) :
    ‖G z‖ ≤ Real.exp (a * (1 - (z.re - l) / (u - l)) + b * ((z.re - l) / (u - l))) := by
  have hB : BddAbove ((norm ∘ G) '' verticalClosedStrip l u) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hM w hw.1 hw.2
  have h := norm_le_interp_of_mem_verticalClosedStrip' (z := z) (f := G)
    (a := Real.exp a) (b := Real.exp b) hlu ⟨hzl, hzu⟩ hd.diffContOnCl hB hl hu
  rwa [Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, Real.log_exp, ← Real.exp_add] at h

/-- Reflection of a scalar holomorphic function across the imaginary axis. -/
private theorem reflected_deriv {f : ℂ → ℂ} {d z : ℂ} (hf : HasDerivAt f d (-conj z)) :
    HasDerivAt (fun w => conj (f (-conj w))) (-conj d) z := by
  have ht : Tendsto (fun w : ℂ => -conj w) (𝓝[≠] z) (𝓝[≠] (-conj z)) := by
    apply continuous_conj.neg.continuousWithinAt.tendsto_nhdsWithin
    intro w hw
    change -conj w ≠ -conj z
    exact fun h => hw (isometry_conj.injective (neg_injective h))
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine ((continuous_conj.tendsto d).comp (hf.comp ht)).neg.congr' ?_
  refine Eventually.of_forall fun w => ?_
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, map_neg, conj_conj]
  rw [neg_sub_neg, ← neg_sub w z, div_neg, neg_neg]

/-- Schwarz estimate for a scalar map into the half-plane `Re w < D`. -/
private theorem half_plane_deriv {w : ℂ → ℂ} {r D : ℝ} {d : ℂ}
    (hr : 0 < r) (hD : 0 < D) (hd : Differentiable ℂ w) (h0 : w 0 = 0)
    (hd0 : HasDerivAt w d 0) (hRe : ∀ z ∈ ball (0 : ℂ) r, (w z).re < D) :
    ‖d‖ ≤ 2 * D / r := by
  let c : ℂ := ↑(2 * D)
  have hc : c ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hnorm (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : ‖w z‖ < ‖c - w z‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply,
      sub_re, sub_im, show c.re = 2 * D from rfl, show c.im = 0 from rfl]
    nlinarith [mul_pos hD (sub_pos.mpr (hRe z hz))]
  have hnz (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : c - w z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hnorm z hz))
  let g : ℂ → ℂ := fun z => w z / (c - w z)
  have hg : DifferentiableOn ℂ g (ball 0 r) :=
    hd.differentiableOn.div (hd.differentiableOn.const_sub c) hnz
  have h0g : g 0 = 0 := by simp [g, h0]
  have hmap : MapsTo g (ball 0 r) (ball (g 0) 1) := by
    intro z hz
    rw [mem_ball, h0g, dist_zero_right]
    change ‖w z / (c - w z)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hnz z hz))]
    exact hnorm z hz
  have hder : HasDerivAt g (d / c) 0 := by
    convert hd0.div (hd0.const_sub c) (hnz 0 (mem_ball_self hr)) using 1
    rw [h0]
    field_simp
    ring
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball hg hmap hr
  rw [hder.deriv, norm_div, show ‖c‖ = 2 * D by
    rw [show c = ((2 * D : ℝ) : ℂ) from rfl, norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]] at h
  rw [div_le_div_iff₀ (by positivity) hr, one_mul] at h
  exact (le_div_iff₀ hr).mpr h

namespace OrbitBounds

variable {G : ℂ → E}

/-- Vertical invariance supplies a uniform bound on every finite-width strip. -/
theorem bounded (h : OrbitBounds G) (l u : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, l ≤ z.re → z.re ≤ u → ‖G z‖ ≤ M := by
  have hc : Continuous (fun x : ℝ => ‖G (x : ℂ)‖) :=
    (h.entire.continuous.comp continuous_ofReal).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc l u)).bddAbove_image hc.continuousOn
  refine ⟨M, fun z hl hu => ?_⟩
  rw [h.vertical]
  exact hM (mem_image_of_mem _ (show z.re ∈ Icc l u from ⟨hl, hu⟩))

/-- If opposite edge values at the same height differ by less than `D`, then
the derivative at the origin has norm at most `D / r`, where `r` is the half-width. -/
theorem paired_deriv (h : OrbitBounds G) {r D : ℝ} (hr : 0 < r)
    (hpair : ‖G (r : ℂ) - G (-(r : ℂ))‖ < D) : ‖deriv G 0‖ ≤ D / r := by
  have hD : 0 < D := (norm_nonneg _).trans_lt hpair
  by_cases hd : deriv G 0 = 0
  · rw [hd, norm_zero]
    positivity
  obtain ⟨φ, hφ, hφd⟩ := exists_dual_vector ℂ _ hd
  change φ (deriv G 0) = (↑‖deriv G 0‖ : ℂ) at hφd
  let f := φ ∘ G
  have hf : Differentiable ℂ f := φ.differentiable.comp h.entire
  have hfd : HasDerivAt f (↑‖deriv G 0‖) 0 := by
    rw [← hφd]
    exact φ.hasFDerivAt.comp_hasDerivAt 0 (h.entire 0).hasDerivAt
  let w : ℂ → ℂ := fun z => f z - conj (f (-conj z)) - (f 0 - conj (f 0))
  have hw : Differentiable ℂ w := by
    have href : Differentiable ℂ (fun z => conj (f (-conj z))) :=
      fun z => (reflected_deriv (hf (-conj z)).hasDerivAt).differentiableAt
    exact (hf.sub href).sub_const _
  have hw0 : w 0 = 0 := by simp [w]
  have hwd : HasDerivAt w (↑(2 * ‖deriv G 0‖)) 0 := by
    have href : HasDerivAt (fun z => conj (f (-conj z))) (-conj (↑‖deriv G 0‖ : ℂ)) 0 :=
      reflected_deriv (by simpa using hfd)
    convert (hfd.sub href).sub_const (f 0 - conj (f 0)) using 1
    rw [ofReal_mul, ofReal_ofNat, conj_ofReal]
    ring
  have hwr (z : ℂ) : (w z).re ≤ ‖G z - G (-conj z)‖ := by
    calc
      _ = (φ (G z - G (-conj z))).re := by simp [w, f]
      _ ≤ ‖φ (G z - G (-conj z))‖ := re_le_norm _
      _ ≤ _ := by simpa only [hφ, one_mul] using φ.le_opNorm (G z - G (-conj z))
  obtain ⟨M, hM⟩ := h.bounded (-r) r
  have hwM (z : ℂ) (hl : -r ≤ z.re) (hu : z.re ≤ r) :
      ‖exp (w z)‖ ≤ Real.exp (M + M) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    exact (hwr z).trans ((norm_sub_le _ _).trans (add_le_add (hM z hl hu)
      (hM (-conj z) (by simp [hu]) (by simp; linarith))))
  let d := ‖G (r : ℂ) - G (-(r : ℂ))‖
  have hedge (z : ℂ) (hz : z.re = -r ∨ z.re = r) : ‖exp (w z)‖ ≤ Real.exp d := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    refine (hwr z).trans ?_
    rw [h.paired]
    rcases hz with hz | hz
    · rw [hz, ofReal_neg, neg_neg, norm_sub_rev]
    · rw [hz]
  have hRe (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : (w z).re < D := by
    rw [mem_ball, dist_zero_right] at hz
    have hzr := abs_le.mp ((abs_re_le_norm z).trans hz.le)
    have he := strip_exp_bound hw.cexp (show -r < r by linarith) hwM
      (fun v hv => hedge v (Or.inl hv)) (fun v hv => hedge v (Or.inr hv)) hzr.1 hzr.2
    rw [Complex.norm_exp, Real.exp_le_exp] at he
    have hre : (w z).re ≤ d := he.trans_eq (by ring)
    exact hre.trans_lt hpair
  have result := half_plane_deriv hr hD hw hw0 hwd hRe
  rw [Complex.norm_of_nonneg (by positivity), mul_div_assoc] at result
  linarith

/-- Interpolate between the central axis and each of the two boundaries. -/
theorem growth (h : OrbitBounds G) {r d : ℝ} (hr : 0 < r)
    (hl : ‖G (-(r : ℂ))‖ ≤ Real.exp d) (hu : ‖G (r : ℂ)‖ ≤ Real.exp d)
    {z : ℂ} (hz : |z.re| ≤ r) : ‖G z‖ ≤ Real.exp (d * |z.re| / r) := by
  have hzero (v : ℂ) (hv : v.re = 0) : ‖G v‖ ≤ Real.exp 0 := by
    rw [h.vertical, hv, ofReal_zero, Real.exp_zero]
    exact h.base
  rcases le_total 0 z.re with hpos | hneg
  · obtain ⟨M, hM⟩ := h.bounded 0 r
    have hu' (v : ℂ) (hv : v.re = r) : ‖G v‖ ≤ Real.exp d := by
      rw [h.vertical, hv]
      exact hu
    have hb := strip_exp_bound h.entire hr hM hzero hu' hpos (abs_le.mp hz).2
    rw [abs_of_nonneg hpos]
    refine hb.trans_eq ?_
    congr 1
    ring
  · obtain ⟨M, hM⟩ := h.bounded (-r) 0
    have hl' (v : ℂ) (hv : v.re = -r) : ‖G v‖ ≤ Real.exp d := by
      rw [h.vertical, hv, ofReal_neg]
      exact hl
    have hb := strip_exp_bound h.entire (neg_lt_zero.mpr hr) hM hl' hzero
      (abs_le.mp hz).1 hneg
    rw [abs_of_nonpos hneg]
    refine hb.trans_eq ?_
    congr 1
    field_simp

/-- At large boundary growth use radius `r / (2d)`. On that disk, the norm
is less than `exp (1/2) < 2`, so the image lies within `3` of the base value. -/
theorem large_deriv (h : OrbitBounds G) {r d : ℝ} (hr : 0 < r) (hd : 1 / 2 ≤ d)
    (hl : ‖G (-(r : ℂ))‖ ≤ Real.exp d) (hu : ‖G (r : ℂ)‖ ≤ Real.exp d) :
    ‖deriv G 0‖ ≤ 6 * d / r := by
  have hd0 : 0 < d := by linarith
  let ρ := r / (2 * d)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρr : ρ ≤ r := (div_le_iff₀ (by positivity : 0 < 2 * d)).mpr
    (le_mul_of_one_le_right hr.le (by linarith))
  have hm : MapsTo G (ball 0 ρ) (ball (G 0) 3) := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hz' := (abs_re_le_norm z).trans_lt hz
    have hx : d * |z.re| / r < 1 / 2 := by
      rw [div_lt_div_iff₀ hr (by norm_num)]
      have hx' := (lt_div_iff₀ (by positivity : 0 < 2 * d)).mp hz'
      nlinarith
    have he : Real.exp (1 / 2) < 2 := by
      rw [Real.exp_half, Real.sqrt_lt' (by norm_num)]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    have hsmall := (h.growth hr hl hu (hz'.le.trans hρr)).trans_lt
      ((Real.exp_lt_exp.mpr hx).trans he)
    rw [mem_ball, dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith [h.base])
  refine (Complex.norm_deriv_le_div_of_mapsTo_ball h.entire.differentiableOn hm hρ).trans_eq ?_
  unfold ρ
  rw [div_div_eq_mul_div]
  ring

end OrbitBounds
end Battery
