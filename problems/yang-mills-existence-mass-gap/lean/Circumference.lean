import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Consequences of the limiting coefficients in
"Local commutation at finite circumference and thermal Wilson transitions".

The analytic trace bound for an individual nonzero coefficient is an input.
The first two results pass from that bound to a relative cone and then a
common translation origin in a possibly infinite sector. These results do
not assume a strict mass, a spectral limit for Yang--Mills or a transfer
construction. The final test separates the two signs at the cone.
-/

namespace Circumference

/-- A fixed nonzero coefficient bounded at arbitrarily large gap lengths
has momentum no greater than the sum of the two energies. -/
theorem relative_cone (p E F b w C : ℝ) (hw : 0 < w)
    (h : ∀ R : ℝ, ∃ t : ℝ, R < t ∧
        Real.exp ((t-b)*|p|-t*(E+F)) * w ≤ C) :
    |p| ≤ E + F := by
  by_contra! hbad
  have hD : 0 < (|p|-(E+F))*w := mul_pos (sub_pos.mpr hbad) hw
  obtain ⟨t,ht,ht'⟩ := h ((C+b*|p| * w)/((|p|-(E+F))*w))
  have ha := (div_lt_iff₀ hD).mp ht
  have hb := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp ((t-b)*|p|-t*(E+F))) hw.le
  linarith only [ha,hb,ht',hw]

/-- One common origin for every momentum label in the sector. -/
theorem sector_origin {ι : Type*} [Nonempty ι] (p E : ι → ℝ)
    (h : ∀ i j : ι, |p i - p j| ≤ E i + E j) :
    ∃ c : ℝ, ∀ i, |p i - c| ≤ E i := by
  let S : Set ℝ := Set.range (fun j => p j - E j)
  have ub : ∀ i, ∀ x ∈ S, x ≤ p i + E i := by
    intro i x hx
    obtain ⟨j,rfl⟩ := hx
    change p j - E j ≤ p i + E i
    linarith only [(abs_le.mp (h j i)).2]
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hS : S.Nonempty := ⟨p j - E j, j, rfl⟩
  have hb : BddAbove S := ⟨p j + E j, ub j⟩
  refine ⟨sSup S, fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [csSup_le hS (ub i)]
  · have hl : p i - E i ≤ sSup S := le_csSup hb ⟨i,rfl⟩
    linarith only [hl]

/-- In particular, the whole family of coefficient estimates implies
one centering before, and independently of, choosing a state. -/
theorem origin_of_trace_bounds {ι : Type*} [Nonempty ι] (p E : ι → ℝ)
    (h : ∀ i j : ι, ∃ b w C : ℝ, 0 < w ∧ ∀ R : ℝ, ∃ t : ℝ, R < t ∧
      Real.exp ((t-b)*|p i-p j|-t*(E i+E j)) * w ≤ C) :
    ∃ c : ℝ, ∀ i, |p i - c| ≤ E i := by
  apply sector_origin
  intro i j
  obtain ⟨b,w,C,hw,hij⟩ := h i j
  exact relative_cone _ _ _ b w C hw hij

theorem necessity {ι : Type*} (p E : ι → ℝ) (c : ℝ)
    (hc : ∀ i, |p i-c| ≤ E i) (i j : ι) :
    |p i-p j| ≤ E i+E j := by
  obtain ⟨a,b⟩ := abs_le.mp (hc i)
  obtain ⟨d,f⟩ := abs_le.mp (hc j)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem vacuum_origin (p c : ℝ) (h : |p-c| ≤ 0) (hp : p = 0) :
    c = 0 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  linarith

theorem round_origin (p c v E r : ℝ)
    (hc : |p-c| ≤ E) (hr : |c-v| ≤ r) :
    |p-v| ≤ E+r := by
  obtain ⟨a,b⟩ := abs_le.mp hc
  obtain ⟨d,f⟩ := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem trace_at_half (L w d i j : ℝ) (h : L = 2*(w+d)) :
    -(L-2*w)*i - d*(j-i) = -d*(i+j) := by
  rw [h]
  ring

theorem pressure_rescale (q g w r L : ℝ) (hL : 0 < L)
    (h : q*r = L) :
    q * (2*(w+g)*r/L) = 2*(w+g) := by
  field_simp
  linarith only [congrArg (fun z : ℝ => (2*(w+g))*z) h]

theorem two_slopes (u v q : ℝ) :
    (u+v-q)-(u-q)=v ∧ q-(-q)=2*q ∧ (u-q)-(-q)=u := by
  constructor
  · ring
  constructor <;> ring

theorem strict_room (τ d : ℝ) (h : |τ| < d) :
    ∃ g R : ℝ, 0 < R ∧ |τ| < 2*R ∧ 2*R < g ∧ g < d := by
  have hp := abs_nonneg τ
  refine ⟨(|τ| + 3*d)/4,(|τ|+d)/4,?_⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem three_run_obstruction (b : ℝ) (n : ℕ) :
    (2:ℝ)^n * b / 2^n = b := by
  field_simp

theorem cost_on_band (p t δ K : ℝ) (hp : |p| ≤ K) (hd : 0 ≤ δ) :
    Real.exp (t*|p|) ≤ Real.exp (δ*K) * Real.exp ((t-δ)*|p|) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp hd]

theorem subcone_weight (p E t ε : ℝ) (ht : 0 ≤ t)
    (he : E ≤ |p| - ε) :
    Real.exp (t*ε) ≤ Real.exp (-t*(E-|p|)) := by
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he ht]

theorem triangle_slack (p q E F : ℝ)
    (hE : |p| ≤ E) (hF : |q| ≤ F) :
    0 ≤ E+F-(p-q) ∧ E+F-(p-q)=(E-p)+(F+q) := by
  constructor
  · linarith only [(abs_le.mp hE).2,(abs_le.mp hF).1]
  · ring

theorem strict_sum_does_not_control_difference :
    ∃ i j p : ℝ, 0 < i ∧ 0 < j ∧ 0 < p ∧
      |p| < i+j ∧ j-i = p := by
  refine ⟨1,2,1,?_⟩
  norm_num

theorem almost_null (p E η : ℝ) (hp : 0 ≤ p) (hη : 0 < η)
    (h : E^2-p^2 < 2*p*η+η^2) :
    E-p < η := by
  by_contra! hn
  have hk : p+η ≤ E := by linarith
  linarith only [mul_self_le_mul_self (by positivity) hk,h]

#print axioms relative_cone
#print axioms sector_origin
#print axioms origin_of_trace_bounds
#print axioms necessity
#print axioms vacuum_origin
#print axioms round_origin
#print axioms trace_at_half
#print axioms pressure_rescale
#print axioms two_slopes
#print axioms strict_room
#print axioms three_run_obstruction
#print axioms cost_on_band
#print axioms subcone_weight
#print axioms triangle_slack
#print axioms strict_sum_does_not_control_difference
#print axioms almost_null

end Circumference
