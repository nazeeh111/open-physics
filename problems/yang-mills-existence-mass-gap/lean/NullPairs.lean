import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
A part of the proof of Null pairs in the transfer support of the stress
tensor. The analytic continuation to the two real parameter curves is
an input. The identity theorem forces the charge to vanish. The local
field theory and the double-cone theorem are outside this file.
-/
noncomputable section
open Filter Set Topology
namespace NullPairs

/-- Restrict an extension to (it,t^2) and (-it,t^2).
An identity on any interior interval suffices. -/
theorem charge_zero {G : ℂ × ℝ → ℂ} {D : Set (ℂ × ℝ)}
    {Q : ℂ} {T t₀ : ℝ} (hT : 0 ≤ T) (ht₀ : t₀ ∈ Icc (0:ℝ) T)
    (analytic : AnalyticOnNhd ℝ G D)
    (plus : ∀ x ∈ Icc (0:ℝ) T, (x • Complex.I, x*x) ∈ D)
    (minus : ∀ x ∈ Icc (0:ℝ) T, (x • (-Complex.I), x*x) ∈ D)
    (hcharge : ∀ᶠ x in 𝓝 t₀,
      x • (G (x • Complex.I, x*x) - G (x • (-Complex.I), x*x)) = 2*Q) :
    Q = 0 := by
  have idA : AnalyticOnNhd ℝ (fun x : ℝ => x) (Icc (0:ℝ) T) := analyticOnNhd_id
  have hp := analytic.comp₂ (idA.smul (analyticOnNhd_const (v := Complex.I)))
    (idA.mul idA) plus
  have hm := analytic.comp₂ (idA.smul (analyticOnNhd_const (v := -Complex.I)))
    (idA.mul idA) minus
  have both := idA.smul (hp.sub hm)
  have eq := both.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := 2*Q)) isPreconnected_Icc ht₀ hcharge
  have e : (0:ℂ) = 2*Q := by simpa using eq (left_mem_Icc.mpr hT)
  exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num)

/-- One can choose a strictly positive lower squared length. -/
theorem ellipse {δ μ a : ℝ} (h : μ < δ)
    (ha : 1 < a) (small : μ < δ*((a-1)/(a+1))^2) :
    (δ+μ)/(δ-μ) < (a+a⁻¹)/2 := by
  have hp : 0 < a := by linarith
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)] at small
  rw [div_lt_div_iff₀ (sub_pos.mpr h) (by norm_num)]
  field_simp
  rw [lt_div_iff₀ hp]
  nlinarith

/-- Bound the invariant mass after the displacement in a null direction. -/
theorem move {b B u κ z v₀ : ℝ}
    (hb : 0 < b) (hB : b < B) (hu : 0 < u)
    (hk : 0 < κ) (hk' : κ < 1)
    (hcut : u ≤ κ*b^2) (hz : (u+b^2)/(2*u) ≤ z)
    (hcost : (κ+2*κ/(1-κ))*B^2 < v₀) :
    u+(B^2-b^2)/(z-1) < v₀ := by
  have lo : (1-κ)/(2*κ) ≤ z-1 := by
    have h1 : (1-κ)/(2*κ) ≤ (u+b^2)/(2*u)-1 := by
      rw [show (u+b^2)/(2*u)-1 = (b^2-u)/(2*u) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have lpos := div_pos (sub_pos.mpr hk') (show 0 < 2*κ by positivity)
  have hi : (B^2-b^2)/(z-1) ≤ 2*κ/(1-κ)*B^2 := by
    calc
      _ ≤ B^2/(z-1) := div_le_div_of_nonneg_right (by nlinarith) (lpos.le.trans lo)
      _ ≤ B^2/((1-κ)/(2*κ)) := div_le_div_of_nonneg_left (sq_nonneg B) lpos lo
      _ = _ := by rw [div_div_eq_mul_div,div_mul_eq_mul_div]; ring
  rw [add_mul] at hcost
  have hh : b^2 ≤ B^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hh hk.le]

/-- The normalization of the displaced null vector and the endpoint square. -/
theorem displacement {z B b x y u : ℝ} (hz : 1 < z) (hq : y = z*x)
    (norm : 2*(y-x) = B^2-b^2) :
    -b^2+2*(x-y) = -B^2 ∧ u+2*x = u+(B^2-b^2)/(z-1) := by
  constructor
  · linarith
  · congr 1
    rw [eq_div_iff (sub_pos.mpr hz).ne']
    nlinarith

/-- Orthogonal angular windows keep the second difference spacelike. -/
theorem separation {s d u v : ℝ} (hs : 0 < s) (hd : 7*s^2/6 ≤ d)
    (hu : u ≤ s^2/8) (hv : v ≤ s^2) :
    s^2 < 2*d-u-v := by nlinarith [sq_pos_of_pos hs]

/-- Constants of the two consecutive charge tests. -/
theorem scales {s r a t B κ μ : ℝ}
    (hs : s = B*t/32) (hk : κ = t^2/8)
    (hr : r^2 = κ*μ) (ha : a = s*r/10*r) :
    a = μ/2560*B*t^3 := by
  calc
    a = s/10*r^2 := by rw [ha]; ring
    _ = _ := by rw [hr,hk,hs]; ring

/-- The two massive endpoints need not have equal invariant mass. -/
theorem rest_feasible {m τ B : ℝ} (h : B^2 ≤ 2*m*τ) :
    m^2 ≤ (m+τ)^2-(τ^2+B^2) := by nlinarith

#print axioms charge_zero
#print axioms ellipse
#print axioms move
#print axioms displacement
#print axioms separation
#print axioms scales
#print axioms rest_feasible

end NullPairs
