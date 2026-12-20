import CQC.RotationBound

/-!
Sharp conversion of the corner reserve to a variance lower bound.
The tangent identities and the norm inequalities used below are
explicit hypotheses. All estimates use rational endpoints.
-/

noncomputable section
namespace CQC.Rotation
open Finset

theorem upper_half_angle {w : ℝ}
    (h : 2*w*91 ≤ 60*(1-w^2)) : w ≤ 3/10 := by
  by_contra! hf
  linarith [mul_pos (sub_pos.mpr hf) (show 0 < w+10/3 by linarith)]

theorem corner_ratio {x b : ℝ}
    (h : 0 ≤ x) (hb : b ≤ x+3/1000) (hl : 0 ≤ b) (hu : x ≤ 451/1000) :
    99/100*(1-x^2) ≤ 1-b^2 := by
  have a : b^2 ≤ (x+3/1000)^2 := by nlinarith
  have d : x^2 ≤ (451/1000:ℝ)^2 := by nlinarith
  linarith

theorem angular_cos_upper {c w a x : ℝ}
    (ha : a ≤ 92/100) (hx : 2/5 ≤ x)
    (hw : 1/5 ≤ w) (hu : w ≤ 3/10)
    (hc : c*(1+w^2) = a*(1-w^2)-x*(2*w)) :
    c ≤ 7/10 := by
  have a1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1-w^2 by nlinarith)
  have x1 := mul_le_mul_of_nonneg_right hx (show 0 ≤ 2*w by linarith)
  have t : (1/5:ℝ)^2 ≤ w^2 := by nlinarith
  have b : c*(1+w^2) ≤ 7/10*(1+w^2) := by linarith
  by_contra! h
  exact (not_lt_of_ge b) (mul_lt_mul_of_pos_right h (by positivity))

theorem joint_angular_cost {c p w : ℝ}
    (hw : -1 ≤ w) (hu : w ≤ 3/10)
    (hp : 2/5 ≤ p) (ht : p ≤ 51/100)
    (hc : 0 ≤ c) (h1 : c ≤ 1)
    (h2 : 1/5 ≤ w → c ≤ 7/10) :
    4*c^2+11*(w+p)^2 ≤ 99/10 := by
  rcases le_total w (1/5) with h | h
  · have cs : c^2 ≤ 1 := by nlinarith
    have ws : (w+p)^2 ≤ (71/100:ℝ)^2 := by
      have l : -(71/100:ℝ) ≤ w+p := by linarith
      have u : w+p ≤ (71/100:ℝ) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
    linarith
  · have cs : c^2 ≤ (7/10:ℝ)^2 := by nlinarith [h2 h]
    have ws : (w+p)^2 ≤ (81/100:ℝ)^2 := by
      have u : w+p ≤ (81/100:ℝ) := by linarith
      nlinarith
    linarith

theorem variance_sum_x {ι : Type} [Fintype ι] (m t c w : ι → ℝ) (p : ℝ)
    (hm : ∀ i, 0 ≤ m i)
    (hh : ∀ i, 4*(c i)^2+11*(w i+p)^2 ≤ 99/10) :
    (∑ i, m i * (2*t i*c i)^2) + 11*(∑ i, m i * (t i*(w i+p))^2)
      ≤ 99/10*(∑ i, m i * (t i)^2) := by
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have s := mul_le_mul_of_nonneg_left (hh i)
    (mul_nonneg (hm i) (sq_nonneg (t i)))
  linarith

theorem variance_z {h n q : ℝ} (hq : 0 ≤ q)
    (hz : q ≤ 4*h+1451/1000*n) :
    q^2 ≤ 20*h^2+11*n^2 := by
  have u : q^2 ≤ (4*h+1451/1000*n)^2 := by nlinarith
  linarith [sq_nonneg (2*h-2*(1451/1000)*n),sq_nonneg n]

theorem sharp_corner {vx vz h n t q gram cost : ℝ}
    (hx : vx+11*n^2 ≤ 99/10*t^2)
    (hq : 0 ≤ q)
    (hz : q ≤ 4*h+1451/1000*n) (hv : vz = q^2)
    (hg : 0 ≤ gram)
    (hc : gram+(2*h^2+99/100*t^2)/10000 ≤ cost) :
    (vx+vz)/100000 ≤ cost := by
  linarith [variance_z hq hz]

theorem sharp_gap_bits {ι : Type} [Fintype ι] (weight cost : ι → ℝ)
    {g vx vz z : ℝ}
    (hn : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (h : ∀ i, (vx+vz)/100000 ≤ cost i)
    (hz : ∑ i, weight i * cost i ≤ 1-z)
    (ht : Real.exp (-(Real.log 2*g)) ≤ z) :
    (vx+vz)/(100000*Real.log 2) ≤ g := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (averaged_cost weight cost hn hs h).trans hz
  have h2 := (Real.add_one_le_exp (-(Real.log 2*g))).trans ht
  rw [div_le_iff₀ (by positivity)]
  linarith

end CQC.Rotation
