import PQSP.Partition
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Dividing a nonnegative polynomial by one nonnegative real quadratic. -/
noncomputable section
namespace PQSP
open Polynomial Complex Filter
open scoped ComplexConjugate Topology

def quad (z : ℂ) : ℝ[X] := X^2 - C (2*z.re)*X + C (normSq z)

theorem quad_map (z : ℂ) :
    (quad z).map ofRealHom = (X-C z)*(X-C (conj z)) := by
  have ha : ofRealHom (2*z.re) = z+conj z := (add_conj z).symm
  have hb : ofRealHom (normSq z) = z*conj z := (mul_conj z).symm
  simp only [quad, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_mul, map_X, map_C]
  rw [ha, hb, _root_.map_add, _root_.map_mul]
  ring

theorem quad_degree (z : ℂ) : (quad z).natDegree = 2 := by
  rw [← natDegree_map ofRealHom, quad_map,
    natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    natDegree_X_sub_C, natDegree_X_sub_C]

theorem quad_eval (z : ℂ) (x : ℝ) :
    (quad z).eval x = ‖(x:ℂ)-z‖^2 := by
  simp only [quad, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
    Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
  ring

theorem real_double {p : ℝ[X]} (hp : p ≠ 0) (h : ∀ x, 0 ≤ p.eval x)
    {a : ℝ} (hr : p.IsRoot a) : (X-C a)^2 ∣ p := by
  have hm : IsLocalMin (fun x => p.eval x) a := by
    exact Filter.Eventually.of_forall fun x => (show p.eval a ≤ p.eval x by rw [hr.eq_zero]; exact h x)
  have he := hm.deriv_eq_zero
  rw [Polynomial.deriv] at he
  exact (le_rootMultiplicity_iff hp).mp ((one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨hr,he⟩)

theorem quad_divides {p : ℝ[X]} (hp : p ≠ 0) (h : ∀ x, 0 ≤ p.eval x)
    {z : ℂ} (hz : (p.map ofRealHom).IsRoot z) : quad z ∣ p := by
  by_cases hr : conj z = z
  · obtain ⟨a,rfl⟩ := conj_eq_iff_real.mp hr
    have ha : p.IsRoot a := by
      have hm := hz.eq_zero
      change (p.map ofRealHom).eval (ofRealHom a) = 0 at hm
      rw [eval_map, eval₂_hom] at hm
      exact ofRealHom.injective (hm.trans (map_zero ofRealHom).symm)
    have he : quad (a:ℂ) = (X-C a)^2 := by
      apply Polynomial.map_injective ofRealHom ofRealHom.injective
      rw [quad_map, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, conj_ofReal, sq]
      rfl
    rw [he]
    exact real_double hp h ha
  · have hc : (p.map ofRealHom).IsRoot (conj z) := by
      have he := hz.map (f := (starRingEnd ℂ))
      have eq : (starRingEnd ℂ).comp ofRealHom = ofRealHom := by
        apply RingHom.ext
        intro x
        exact conj_ofReal x
      rw [Polynomial.map_map, eq] at he
      exact he
    rw [← map_dvd_map' ofRealHom, quad_map]
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hr)))).mul_dvd
      (dvd_iff_isRoot.mpr hz) (dvd_iff_isRoot.mpr hc)

theorem quotient_nonneg {p q : ℝ[X]} {z : ℂ} (h : ∀ x, 0 ≤ p.eval x) (he : p = quad z*q) :
    ∀ x, 0 ≤ q.eval x := by
  have good (x : ℝ) (hx : x ≠ z.re) : 0 ≤ q.eval x := by
    have hh := h x
    rw [he, eval_mul, quad_eval] at hh
    have hp : 0 < ‖(x:ℂ)-z‖ := by
      apply norm_pos_iff.mpr
      exact sub_ne_zero.mpr (fun e => hx (congrArg Complex.re e))
    exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos hp)
  intro x
  by_cases hx : x = z.re
  · subst x
    have lim : Tendsto (fun x => q.eval x) (𝓝[≠] z.re) (𝓝 (q.eval z.re)) :=
      q.continuous.continuousAt.continuousWithinAt
    apply ge_of_tendsto lim
    exact Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => good y hy)
  · exact good x hx

end PQSP
