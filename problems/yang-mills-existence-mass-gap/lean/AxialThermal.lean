import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite and scalar steps for "Local contractions and the low-temperature
pressure of Wilson transfers". The analytic continuations, operator limits,
identifications with Wilson integrals and asymptotic theorem are outside
the scope of this file.
-/

open scoped BigOperators
namespace AxialThermal

/-- The two copies have independent real motions. The two remaining
circular gaps have the same size. Here P is the half period. -/
theorem projected_gaps (P d q r a : ℝ)
    (hq : -d + a < q) (hQ : q < P-d-a)
    (hr : -d + a < r) (hR : r < P-d-a) :
    a < d+q ∧ a < d+r ∧ a < P-d-(q+r)/2 := by
  constructor
  · linarith
  constructor <;> linarith

theorem retained_margin (l r z δ : ℝ)
    (hr : 256 < l/2-r) (hz : |z| ≤ l/2+1) (hd : |δ| ≤ 1) :
    r/2 + |z|/2 + |δ| + 32 < (l-64)/2 := by
  linarith

theorem harmonic_gain (A b k h : ℝ) (hk : 0 ≤ k) (hb : h ≤ b/2) :
    A - b*k + h*k ≤ A - b*k/2 := by
  linarith only [mul_le_mul_of_nonneg_right hb hk]

/-- The word coefficient at minimal total energy cannot use
an edge of strictly larger energy. -/
theorem all_minimal {ι : Type*} (s : Finset ι) (v : ι → ℝ) (m : ℝ)
    (hl : ∀ i ∈ s, m ≤ v i)
    (hs : ∑ i ∈ s, v i = (s.card : ℝ)*m) :
    ∀ i ∈ s, v i = m := by
  intro i hi
  refine le_antisymm ?_ (hl i hi)
  by_contra! h
  have hh : (∑ _i ∈ s, m) < ∑ j ∈ s, v j :=
    Finset.sum_lt_sum hl ⟨i,hi,h⟩
  simp [hs] at hh

/-- The finite interval argument on a central summand, in units
of the momenta multiplied by the chosen cone coefficient. -/
theorem finite_center {ι : Type*} (s : Finset ι) (q e : ι → ℝ)
    (hn : s.Nonempty)
    (h : ∀ i ∈ s, ∀ j ∈ s, |q i - q j| ≤ e i + e j) :
    ∃ c : ℝ, ∀ i ∈ s, |q i - c| ≤ e i := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s (fun i => q i-e i) hn
  refine ⟨q j-e j, ?_⟩
  intro i hi
  obtain ⟨a,_⟩ := abs_le.mp (h i hi j hj)
  have b : q i-e i ≤ q j-e j := hm i hi
  rw [abs_le]
  constructor <;> linarith

/-- The one-scale rank and heat constants for two separated arcs. -/
theorem constants :
    (2:ℝ) < 5/2 ∧ (5:ℝ) < 4096/100 ∧
    (2:ℝ)^16 / 8 ≥ 4096 ∧ (2:ℝ)^16 * (1+1/8) < 2^23/16 ∧
    (4:ℝ)*2^23 ≤ 2*2^25 ∧ (2:ℝ)^29 - 2*2^25 > 2^25 := by
  norm_num

theorem column_rate (E b ρ : ℝ)
    (hE : 0 ≤ E) (hr : 100*ρ ≤ b) (hb : 0 ≤ b) :
    2*ρ*E + (ρ*E - b*E)/2 ≤ -b*E/3 := by
  linarith only [mul_le_mul_of_nonneg_right hr hE, mul_nonneg hb hE]

theorem telescoping_rate (E b ρ : ℝ)
    (hE : 0 ≤ E) (hr : 100*ρ ≤ b) (hb : 0 ≤ b) :
    2*ρ*(E+1) - b*E/3 ≤ 2*ρ - b*E/4 := by
  linarith only [mul_le_mul_of_nonneg_right hr hE, mul_nonneg hb hE]

/-- Weights left after the first endpoint contraction. -/
theorem first_weights (x y u v : ℝ) (hy : y ≠ 0) (hv : v ≠ 0) :
    (x/y)*(u/v)*(x*u)*(y*v) = x^2*u^2 := by
  field_simp
  ring

theorem last_weights (x y u v : ℝ) (hx : x ≠ 0) (hu : u ≠ 0) :
    (y/x)*(v/u)*(x*u)*(y*v) = y^2*v^2 := by
  field_simp
  ring

/-- Endpoint Cauchy--Schwarz after applying the square root of
the doubled positive transfer and flattening all indices. -/
theorem endpoint {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (w h z : ℝ) (hz : 0 ≤ z) (hw : w^2 = ∑ i ∈ s, u i*v i)
    (hu : ∑ i ∈ s, (u i)^2 ≤ h^2*z)
    (hv : ∑ i ∈ s, (v i)^2 ≤ h^2*z) :
    w^2 ≤ h^2*z := by
  have h0 : 0 ≤ h^2*z := by positivity
  have hfirst := Finset.sum_mul_sq_le_sq_mul_sq s u v
  rw [← hw] at hfirst
  have hlast := hfirst.trans (mul_le_mul hu hv
       (Finset.sum_nonneg fun i _ => sq_nonneg (v i)) h0)
  nlinarith only [hlast,h0,sq_nonneg w]

/-- Once the adjoint of a contraction has been applied, sum
the separate upper bounds with no dimension factor. -/
theorem end_sum {ι : Type*} (s : Finset ι) (h : ι → ℝ)
    (w : ι → ι → ℝ) (z : ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, w i j ≤ h i ^ 2 * h j ^ 2 * z) :
    ∑ i ∈ s, ∑ j ∈ s, w i j ≤ (∑ i ∈ s, h i ^ 2)^2*z := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, h i ^ 2 * h j ^ 2 * z :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hw i hi)
    _ = _ := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      simp_rw [Finset.sum_mul]

/-- Contraction estimate after partial traces, in separate
eigenbases of the remaining two positive matrices. -/
theorem joint_trace {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℝ) (b : κ → ℝ) (d : ι → κ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ j ∈ t, 0 ≤ b j)
    (hd : ∀ i ∈ s, ∀ j ∈ t, (d i j)^2 ≤ 1) :
    (∑ i ∈ s, ∑ j ∈ t, a i * b j * (d i j)^2) ≤
        (∑ i ∈ s, a i) * ∑ j ∈ t, b j := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  simpa using mul_le_mul_of_nonneg_left (hd i hi j hj) (mul_nonneg (ha i hi) (hb j hj))

theorem stretch (b a L z c : ℝ)
    (ha : a ≤ L) (hb : 0 ≤ b) (hbL : b < L) (hz : 0 ≤ z)
    (hc : 0 ≤ c) (hba : b ≤ a) :
    (L-a)/(L-b)*c + (a-b)/(L-b)*z ≤ c + a/L*z := by
  have hL : 0 < L := by linarith
  have hg : 0 < L-b := by linarith
  apply add_le_add
  · have h1 : (L-a)/(L-b) ≤ 1 := by rw [div_le_iff₀ hg]; linarith
    simpa using mul_le_mul_of_nonneg_right h1 hc
  · apply mul_le_mul_of_nonneg_right _ hz
    rw [div_le_div_iff₀ hg hL]
    linarith only [mul_le_mul_of_nonneg_left ha hb]

theorem sum_lengths {ι : Type*} (s : Finset ι) (m : ι → ℝ)
    (v L t : ℝ) (hv : 0 < v) (hL : 0 < L) (ht : 0 ≤ t)
    (h : ∑ i ∈ s, m i*v ≤ L) :
    (∑ i ∈ s, (m i-1)*t/L) ≤ t/v := by
  rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul] at h
  rw [div_le_div_iff₀ hL hv]
  have h1 : 0 ≤ ∑ _i ∈ s, (1:ℝ) := by simp
  linarith only [mul_le_mul_of_nonneg_right h ht, mul_nonneg (mul_nonneg h1 ht) hv.le]

theorem positive_record_window (T x : ℝ) (hT : 16 ≤ T*(1/256))
    (hx : 1/256 ≤ x) : 8 ≤ T*x := by
  have ht : 0 ≤ T := by linarith
  linarith only [hT,mul_le_mul_of_nonneg_left hx ht]

/-- Write e = x^25 and t = x^(-24) in the counting bound. -/
theorem count_scale (x : ℝ) (hx : x ≠ 0) :
    (1/x^24)*x^25 = x := by
  field_simp
  ring

#print axioms projected_gaps
#print axioms retained_margin
#print axioms harmonic_gain
#print axioms all_minimal
#print axioms finite_center
#print axioms constants
#print axioms column_rate
#print axioms telescoping_rate
#print axioms first_weights
#print axioms last_weights
#print axioms endpoint
#print axioms end_sum
#print axioms joint_trace
#print axioms stretch
#print axioms sum_lengths
#print axioms positive_record_window
#print axioms count_scale

end AxialThermal
