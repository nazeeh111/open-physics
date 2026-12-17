import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Radial quantities for the qubit entropy. We work at positive radius less than one.
The inverse hyperbolic tangent is defined using natural logarithms.
-/

open Set Filter Topology

noncomputable section
namespace CQC

def A (r : ℝ) : ℝ := (Real.log (1+r) - Real.log (1-r)) / 2
def k (r : ℝ) : ℝ := 1 - r / A r
def L (r : ℝ) : ℝ := r^2 / k r

@[simp] theorem A_zero : A 0 = 0 := by simp [A]

theorem hasDeriv_A {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasDerivAt A (1/(1-r^2)) r := by
  have h1 : 1 + r ≠ 0 := by linarith
  have h2 : 1 - r ≠ 0 := by linarith
  have h3 : 1 - r^2 ≠ 0 := by nlinarith
  have hx := hasDerivAt_id' r
  have a := (hx.const_add 1).log h1
  have b := (hx.const_sub 1).log h2
  convert (a.sub b).div_const 2 using 1
  field_simp
  ring

theorem incOn {f d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hp : ∀ t ∈ Ioo a b, 0 < d t) : f a < f b := by
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope f d hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hpos := hp t ht
  rw [h] at hpos
  exact sub_pos.mp ((lt_div_iff₀ (sub_pos.mpr hab)).mp hpos |>.trans_le' (by simp))

theorem A_lower {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    r + r^3/3 < A r := by
  have aux := incOn (f := fun t => A t - (t+t^3/3))
    (d := fun t => 1/(1-t^2) - (1+3*t^2*1/3)) hr
    (fun t ht => by
      have hx := hasDerivAt_id' t
      convert (hasDeriv_A ht.1 (ht.2.trans_lt hr1)).sub
        (hx.add ((hx.pow 3).div_const 3)) using 1)
    (fun t ht => by
      have ht1 := ht.2.trans hr1
      have hp : 0 < 1-t^2 := by nlinarith [ht.1]
      rw [sub_pos, lt_div_iff₀ hp]
      nlinarith [show 0 < t^4 from pow_pos ht.1 4])
  simpa only [A_zero, zero_pow (by decide : 3 ≠ 0), zero_div, add_zero, sub_zero,
    sub_pos] using aux

theorem A_upper {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    A r < r+r^3/(3*(1-r^2)) := by
  let c := 1/(1-r^2)
  have hc : 0 < 1-r^2 := by nlinarith
  have aux := incOn (f := fun t => (t+c*(t^3/3)) - A t)
    (d := fun t => (1+c*(3*t^2*1/3)) - 1/(1-t^2)) hr
    (fun t ht => by
      have hx := hasDerivAt_id' t
      convert (hx.add (((hx.pow 3).div_const 3).const_mul c)).sub
        (hasDeriv_A ht.1 (ht.2.trans_lt hr1)) using 1)
    (fun t ht => by
      have ht1 := ht.2.trans hr1
      have hp : 0 < 1-t^2 := by nlinarith [ht.1]
      dsimp [c]
      rw [sub_pos, div_lt_iff₀ hp]
      field_simp
      rw [lt_div_iff₀ hc]
      nlinarith [mul_pos (sq_pos_of_pos ht.1)
        (sub_pos.mpr ((sq_lt_sq₀ ht.1.le hr.le).mpr ht.2))])
  simp only [A_zero, zero_pow (by decide : 3 ≠ 0), zero_div, mul_zero, zero_add, sub_zero,
    sub_pos] at aux
  convert aux using 1
  dsimp [c]
  field_simp
  ring

theorem A_gt {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : r < A r := by
  exact lt_trans (lt_add_of_pos_right _ (by positivity)) (A_lower hr hr1)

theorem k_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 < k r := by
  have h := A_gt hr hr1
  exact sub_pos.mpr ((div_lt_iff₀ (hr.trans h)).mpr (by simpa using h))

theorem k_bounds {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    r^2 / (3 + r^2) < k r ∧ k r < r^2 / (3-2*r^2) := by
  have hA := hr.trans (A_gt hr hr1)
  have hd : 0 < 3-2*r^2 := by nlinarith
  have h3 : 0 < 1-r^2 := by nlinarith
  constructor
  · rw [k, lt_sub_comm, div_lt_iff₀ hA]
    field_simp
    rw [lt_div_iff₀ (show 0 < 3+r^2 by positivity)]
    linarith [A_lower hr hr1]
  · rw [k, sub_lt_comm, lt_div_iff₀ hA]
    have hu := A_upper hr hr1
    field_simp at hu ⊢
    rw [lt_div_iff₀ (show 0 < 3*(1-r^2) by positivity)] at hu
    rw [div_lt_iff₀ hd]
    linarith

theorem k_lt_sq {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : k r < r^2 := by
  apply lt_trans (k_bounds hr hr1).2
  rw [div_lt_iff₀ (show 0 < 3-2*r^2 by nlinarith)]
  nlinarith [mul_pos (sq_pos_of_pos hr) (show 0 < 1-r^2 by nlinarith)]

theorem radial_bounds {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    3-2*r^2 < L r ∧ L r < 3+r^2 := by
  have hp := k_pos hr hr1
  obtain ⟨hl, hu⟩ := k_bounds hr hr1
  rw [div_lt_iff₀ (show 0 < 3+r^2 by positivity)] at hl
  rw [lt_div_iff₀ (show 0 < 3-2*r^2 by nlinarith)] at hu
  rw [L, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> nlinarith

def dk (r : ℝ) : ℝ := (1-k r)*(r^2-k r)/(r*(1-r^2))

theorem hasDeriv_k {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : HasDerivAt k (dk r) r := by
  have ha := hr.trans (A_gt hr hr1)
  have hc : 0 < 1-r^2 := by nlinarith
  convert (((hasDerivAt_id' r).div (hasDeriv_A hr.le hr1) ha.ne').const_sub 1) using 1
  dsimp [dk, k]
  field_simp
  ring

theorem dk_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 < dk r := by
  have h := k_lt_sq hr hr1
  exact div_pos (mul_pos (by nlinarith) (sub_pos.mpr h)) (mul_pos hr (by nlinarith))

theorem k_strict {s r : ℝ} (hs : 0 < s) (hsr : s < r) (hr1 : r < 1) :
    k s < k r := by
  apply incOn (d := dk) hsr
  · intro t ht
    exact hasDeriv_k (hs.trans_le ht.1) (ht.2.trans_lt hr1)
  · intro t ht
    exact dk_pos (hs.trans ht.1) (ht.2.trans hr1)

end CQC
