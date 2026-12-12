import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The spectral parameter s is the largest root of the shifted
cubic appearing in the one-private-qubit strategies of Xiang and Patel. -/

namespace Cloning

noncomputable section

def poly (x : ℝ) := x ^ 3 - 2 * x ^ 2 - 17 * x + 2

def denom (x : ℝ) := (x - 2) * (x + 1)^2

def majorant (s x : ℝ) := s^2 - 3 + s * x + x^2

structure Root (s : ℝ) : Prop where
  lo : 519/100 < s
  hi : s < 520/100
  zero : poly s = 0

theorem root_exists : ∃ s, Root s := by
  have hc : Continuous poly :=
    ((((continuous_id.pow 3).sub
      (continuous_const.mul (continuous_id.pow 2))).sub
      (continuous_const.mul continuous_id)).add continuous_const)
  have hlo : poly (519/100) < 0 := by norm_num [poly]
  have hhi : 0 < poly (520/100) := by norm_num [poly]
  obtain ⟨x, ⟨hx, hy⟩, hz⟩ :=
    intermediate_value_Icc (show (519:ℝ)/100 ≤ 520/100 by norm_num)
      hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hlo.le, hhi.le⟩)
  refine ⟨x, lt_of_le_of_ne hx ?_, lt_of_le_of_ne hy ?_, hz⟩
  · intro he
    rw [he, hz] at hlo
    exact lt_irrefl _ hlo
  · intro he
    rw [← he, hz] at hhi
    exact lt_irrefl _ hhi

theorem poly_strict {s t : ℝ} (hs : 5 ≤ s) (hst : s < t) : poly s < poly t := by
  have hf : 0 < s^2 + s*t + t^2 - 2*(s+t) - 17 := by
    nlinarith [sq_nonneg (s-5), sq_nonneg (t-5),
      mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (le_trans hs hst.le))]
  unfold poly
  nlinarith only [mul_pos (sub_pos.mpr hst) hf]

theorem Root.largest {s : ℝ} (h : Root s) {t : ℝ} (ht : poly t = 0) : t ≤ s := by
  by_contra! hh
  have hh' := poly_strict (show 5 ≤ s by linarith [h.lo]) hh
  rw [ht, h.zero] at hh'
  exact lt_irrefl _ hh'

theorem Root.unshift {s : ℝ} (h : Root s) :
    (s+4)^3 - 14*(s+4)^2 + 47*(s+4) - 26 = 0 := by
  have q := h.zero
  unfold poly at q
  linarith

/-- The three eigenvector entries are scaled to avoid division.
The eigenvalue for the Gram matrix with its diagonal removed is s. -/
theorem Root.quotient {s : ℝ} (h : Root s) :
    let a := 2 * (s - 1)
    let b := 4 * s
    let c := s * (s - 1)
    0 < a ∧ 0 < b ∧ 0 < c ∧
    2*c = s*a ∧ b + 4*c = s*b ∧ a + 4*b + c = s*c := by
  have q := h.zero
  unfold poly at q
  have hs : 0 < s := by linarith [h.lo]
  have ht : 0 < s - 1 := by linarith [h.lo]
  dsimp
  exact ⟨by positivity, by positivity, by positivity, by ring, by ring, by linarith⟩

theorem Root.coefficients {s : ℝ} (h : Root s) :
    (s - 1)*denom s = 16*(s^2+s) ∧
    16 ≤ (s^2+s+2)/2 ∧ 4 ≤ (s-1)^2/4 ∧ 7 ≤ denom s/16 := by
  have hp := h.zero
  unfold poly at hp
  have hs := h.lo
  unfold denom
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hp, congrArg (fun z : ℝ => s*z) hp]
  · nlinarith [sq_nonneg (s - 519/100)]
  · nlinarith [sq_nonneg (s - 519/100)]
  · nlinarith [sq_nonneg (s - 519/100)]

theorem Root.resolvent {s : ℝ} (h : Root s) (x : ℝ) (l : -2 ≤ x) (u : x ≤ 2) :
    denom s / (s-x) ≤ majorant s x ∧ (s-1)^2 ≤ majorant s x := by
  have hs : 5 < s := by linarith [h.lo]
  have hx : 0 < s - x := by linarith
  unfold denom majorant
  constructor
  · apply (div_le_iff₀ hx).mpr
    linarith only [mul_nonneg (show 0 ≤ 2 - x by linarith) (sq_nonneg (x+1))]
  · linarith only [mul_nonneg (show 0 ≤ x+2 by linarith)
      (show 0 ≤ s + x - 2 by linarith)]

/-- Assemble the analytic estimates in the restricted theorem.
n is the total endpoint mass and g the squared endpoint difference. -/
theorem Root.assemble {s : ℝ} (h : Root s) {n e d g T J r : ℝ}
    (he : 0 ≤ e) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (traceBound : 2*n - T ≤ 16*e + 4*d + 7*g)
    (moment : J ≤ (s^2+s+2)*(n-e/2) - T - (s-1)^2*d/4)
    (res : denom s * r ≤ J) :
    n - g + 16*r ≤ s*n := by
  obtain ⟨hi,h1,h2,h3⟩ := h.coefficients
  have hpos : 0 < denom s := by linarith
  apply le_of_mul_le_mul_left _ hpos
  linarith only [mul_le_mul_of_nonneg_right h1 he, mul_le_mul_of_nonneg_right h2 hd,
    mul_le_mul_of_nonneg_right h3 hg, traceBound, moment, res,
    congrArg (fun z : ℝ => z*n) hi]

end

end Cloning
