import CQC.CoverContact
import CQC.HiddenEntropy
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The entropy surface and its global affine minorants. Minima are taken
on the entire closed disk, including the pure boundary. -/

noncomputable section
namespace CQC.Cover.Support
open Set Filter Topology MeasureTheory

open CQC.MomentLift

def surface (x z : ℝ) := g (Real.sqrt (x^2+z^2)) - g x - g z

theorem g_swap (x : ℝ) : g (-x) = g x := by
  rw [g,g]
  simp only [sub_neg_eq_add,← sub_eq_add_neg]
  rw [add_comm]

theorem g_abs (x : ℝ) : g |x| = g x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,g_swap]

theorem surface_x0 (z : ℝ) : surface 0 z = 0 := by
  have h : g 0 = 0 := by simp [g]
  rw [surface,h,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq_eq_abs,g_abs]
  ring

theorem surface_swap (x z : ℝ) : surface x z = surface z x := by
  unfold surface
  rw [add_comm (x^2)]
  ring

theorem surface_signs (x z : ℝ) : surface |x| |z| = surface x z := by
  rw [surface,surface,sq_abs,sq_abs,g_abs,g_abs]

theorem continuous_g : Continuous g := by
  have a : Continuous (fun t : ℝ => (1+t)*Real.log (1+t)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id')
  have b : Continuous (fun t : ℝ => (1-t)*Real.log (1-t)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
  exact (a.add b).div_const 2

theorem continuous_surface : Continuous (fun p : ℝ × ℝ => surface p.1 p.2) := by
  unfold surface
  exact ((continuous_g.comp (Real.continuous_sqrt.comp
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).sub
      (continuous_g.comp continuous_fst)).sub (continuous_g.comp continuous_snd)

theorem surface_along {x z : ℝ → ℝ} {a b t : ℝ} (hx : HasDerivAt x a t)
    (hz : HasDerivAt z b t) (hs : 0 < x t ^ 2 + z t ^ 2) (hd : x t ^ 2 + z t ^ 2 < 1) :
    HasDerivAt (fun r => surface (x r) (z r))
      (slope (x t^2+z t^2) (x t)*a + slope (x t^2+z t^2) (z t)*b) t := by
  have px := Hidden.deriv_g
    (show x t ^ 2 < 1 by linarith only [hd,sq_nonneg (z t)])
  have pz := Hidden.deriv_g
    (show z t ^ 2 < 1 by linarith only [hd,sq_nonneg (x t)])
  have pr := Hidden.deriv_g (show Real.sqrt (x t ^ 2 + z t ^ 2) ^ 2 < 1 by
    rw [Real.sq_sqrt hs.le];exact hd)
  have hh := pr.comp t (((hx.pow 2).add (hz.pow 2)).sqrt hs.ne')
  convert (hh.sub (px.comp t hx)).sub (pz.comp t hz) using 1
  norm_num [slope,H]
  ring

theorem surface_partial {x z : ℝ} (hs : 0 < x ^ 2 + z ^ 2) (hd : x ^ 2 + z ^ 2 < 1) :
    HasDerivAt (fun r => surface r z) (slope (x^2+z^2) x) x := by
  simpa using surface_along (hasDerivAt_id' x) (hasDerivAt_const x z) hs hd

def Low (p q a b : ℝ) :=
  a^2+b^2 ≤ 1 ∧ ∀ x z : ℝ, x^2+z^2 ≤ 1 →
    surface a b-p*a-q*b ≤ surface x z-p*x-q*z


def unitDisk : Set (ℝ × ℝ) := {v | v.1^2+v.2^2 ≤ 1}

theorem unitDisk_closed : IsClosed unitDisk := by
  let F (v : ℝ × ℝ) := v.1^2+v.2^2
  have hf : Continuous F := by unfold F;fun_prop
  exact isClosed_le hf (continuous_const (y := (1:ℝ)))

theorem unitDisk_compact : IsCompact unitDisk := by
  let h : IsCompact (Icc (-1:ℝ) 1) := isCompact_Icc
  refine (h.prod h).of_isClosed_subset unitDisk_closed ?_
  rintro ⟨x,z⟩ (he : x^2+z^2 ≤ 1)
  have hp : x^2 ≤ 1 := by linarith only [he,sq_nonneg z]
  have hq : z^2 ≤ 1 := by linarith only [he,sq_nonneg x]
  exact ⟨abs_le.mp ((sq_le_one_iff_abs_le_one x).mp hp),
    abs_le.mp ((sq_le_one_iff_abs_le_one z).mp hq)⟩

theorem continuous_low (p q : ℝ) :
    Continuous (fun v : ℝ × ℝ => surface v.1 v.2-p*v.1-q*v.2) := by
  have a : Continuous (fun v : ℝ × ℝ => p*v.1) := by fun_prop
  have b : Continuous (fun v : ℝ × ℝ => q*v.2) := by fun_prop
  exact (continuous_surface.sub a).sub b

theorem low_exists (p q : ℝ) : ∃ a b, Low p q a b := by
  have hn : unitDisk.Nonempty :=
    ⟨(0,0),by change (0:ℝ)^2+0^2 ≤ 1;norm_num⟩
  obtain ⟨v,h,he⟩ := unitDisk_compact.exists_isMinOn hn (continuous_low p q).continuousOn
  refine ⟨v.1,v.2,h,?_⟩
  intro a b hg
  have hmin := he (show (a,b) ∈ unitDisk from hg)
  exact hmin

theorem Low.ordered {p q a b : ℝ} (h : Low p q a b) (hp : 0 < p) (hq : p < q) :
    0 ≤ a ∧ a ≤ b := by
  have ht := h.2 |a| |b| (by rw [sq_abs,sq_abs];exact h.1)
  rw [surface_signs] at ht
  have h' := h.2 b a (by rw [add_comm];exact h.1)
  rw [surface_swap b] at h'
  constructor
  · by_contra! e
    rw [abs_of_neg e] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left (le_abs_self b) (hp.trans hq).le,
      mul_neg_of_pos_of_neg hp e]
  · by_contra! e
    linarith only [h',mul_pos (sub_pos.mpr hq) (sub_pos.mpr e)]

end CQC.Cover.Support
