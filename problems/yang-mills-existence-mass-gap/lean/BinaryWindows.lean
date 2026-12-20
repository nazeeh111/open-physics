
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The three disagreement probabilities, reduction to a dense family, phase averaging
and exclusion of the whole open spectral interval. A spectral resolution and its
restriction identity, the approximation of observations and the supplied bounds
on the probabilities are hypotheses of the mathematical application.
-/
noncomputable section
namespace BinaryWindows
open MeasureTheory Set Finset

def form (q a b c : ℝ) : ℝ := c - (1+q)*b + q*a

/-- If both copies have mean μ then the disagreement is 2*(μ - joint success). -/
theorem disagreement (μ q a b c : ℝ) :
    form q (2*(μ-a)) (2*(μ-b)) (2*(μ-c)) = -2*form q a b c := by
  unfold form
  ring

theorem heat_symbol (q z : ℝ) : form q 1 z (z^2) = (q-z)*(1-z) := by
  unfold form
  ring

theorem energy_interval {g d E : ℝ} (hd : 0 < d) :
    Real.exp (-d*E) ∈ Ioo (Real.exp (-d*g)) 1 ↔ E ∈ Ioo (0:ℝ) g := by
  simp only [Set.mem_Ioo,Real.exp_lt_exp,Real.exp_lt_one_iff]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨lt_of_mul_lt_mul_left (by nlinarith : d*0 < d*E) hd.le,
      lt_of_mul_lt_mul_left (by nlinarith : d*E < d*g) hd.le⟩
  · rintro ⟨h,k⟩
    constructor <;> nlinarith [mul_pos hd h, mul_lt_mul_of_pos_left k hd]

/-- Finite rounding identity. The marginal collision probabilities enter
only on the diagonal. The weights r encode common independent coin draws. -/
theorem shared_rounding {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (w : ι → ι → ℝ) (r : κ → ℝ) (a : ι → ℝ) (b : κ → ι → ℝ)
    (h : ∀ i j, (∑ k, r k * (b k i * b k j)) =
      a i * a j + if i = j then a i * (1-a i) else 0) :
    (∑ k, r k * ∑ i, ∑ j, w i j * (b k i * b k j)) =
      (∑ i, ∑ j, w i j * (a i * a j)) + ∑ i, w i i * (a i * (1-a i)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [show ∀ k j, r k * (w i j * (b k i * b k j)) =
    w i j * (r k * (b k i * b k j)) from fun k j => mul_left_comm _ _ _]
  simp_rw [← Finset.mul_sum, h, mul_add, Finset.sum_add_distrib]
  simp [mul_ite]

/-- A binary test never needs a positive slack of more than (1-q)^2/8
for unit indicators on a positive contraction after centering.
This bound by itself does not imply an excluded interval. -/
theorem quadratic_budget {q v z : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1/4) :
    -2*v*((q-z)*(1-z)) ≤ (1-q)^2/8 := by
  nlinarith only [mul_nonneg hv (sq_nonneg (2*z-1-q)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (1-q))]

/-- The measured increment inequality is uniform for every real bounded
observation. No division by a small conditional variance is made. -/
theorem one_step {x a c v η : ℝ}
    (hcov : x^2 ≤ c*a*x + η) (hm : a^2 = x^2+v) :
    (1-c^2)*x^2 ≤ c^2*v + 2*η := by
  have hsq := sq_nonneg (x-c*a)
  linarith only [hcov,hsq,congrArg (fun t : ℝ => c^2*t) hm]

theorem recurrence (U ε : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ j : ℕ, U (j+1) ≤ ρ*U j + ε j) (k : ℕ) :
    U k ≤ ρ^k * U 0 + ∑ i ∈ range k, ρ^(k-1-i) * ε i := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (h k).trans ((add_le_add_right (mul_le_mul_of_nonneg_left ih hρ) (ε k)).trans ?_)
    rw [sum_range_succ, pow_succ', mul_add, mul_assoc, mul_sum, add_assoc]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    refine le_of_eq (congrArg (fun a : ℝ => ρ * (ρ^k * U 0) + (a + ε k)) ?_)
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← mul_assoc, ← pow_succ', show k-1-i+1 = k-i by omega]

/-- The two boundary movements give a signed difference of losses. -/
theorem antipodal {u w c d : ℝ} (ha : d ≤ w) (hb : u = c - d) :
    c-w ≤ u := by linarith

/-- Excluding an open interval requires the sign on the entire dense *linear*
family. The signed integral is the form at the restricted spectral vector. -/
theorem exclude {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (q : ℝ) (S : Set H) (hS : Dense S)
    (P : H →L[ℂ] H) (ν : H → Measure ℝ) [∀ v, IsFiniteMeasure (ν v)]
    (f : H → ℝ) (hf : Continuous f) (h : ∀ x ∈ S, 0 ≤ f x)
    (hs : ∀ v, ‖P v‖^2 = (ν v).real (Ioo q 1))
    (hcut : ∀ v, f (P v) =
      -(∫ z in Ioo q (1:ℝ), (z-q)*(1-z) ∂(ν v))) :
    P = 0 := by
  have hall : ∀ v : H, 0 ≤ f v := fun v =>
    closure_minimal (show S ⊆ {x | (0:ℝ) ≤ f x} from fun x hx => h x hx)
      (isClosed_le continuous_const hf) (hS v)
  ext v
  have hz : ν v (Ioo q 1) = 0 := by
    by_contra hn
    have hnn : ∀ᵐ z ∂ (ν v).restrict (Ioo q 1), 0 ≤ (z-q)*(1-z) := by
      filter_upwards [ae_restrict_mem (μ := ν v) measurableSet_Ioo] with z hz
      exact mul_nonneg (sub_nonneg.mpr hz.1.le) (sub_nonneg.mpr hz.2.le)
    have hcont : Continuous (fun z : ℝ => (z-q)*(1-z)) :=
      (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)
    have hint : IntegrableOn (fun z : ℝ => (z-q)*(1-z)) (Ioo q 1) (ν v) :=
      (hcont.continuousOn.integrableOn_compact (μ := ν v) isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hsupp : Ioo q 1 ⊆ Function.support (fun z : ℝ => (z-q)*(1-z)) :=
      fun z hz => (mul_pos (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)).ne'
    have hpos : 0 < (ν v).restrict (Ioo q 1)
        (Function.support (fun z : ℝ => (z-q)*(1-z))) := by
      refine lt_of_lt_of_le ?_ (measure_mono hsupp)
      simpa [Measure.restrict_apply measurableSet_Ioo] using (pos_iff_ne_zero.mpr hn)
    have hstrict := (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr hpos
    have hnon := hall (P v)
    rw [hcut] at hnon
    exact (not_lt_of_ge (neg_nonneg.mp hnon)) hstrict
  have hv := hs v
  rw [(measureReal_eq_zero_iff).mpr hz] at hv
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)

/-- The zero average of a continuous nonnegative spectral response kills even
a character of individual probability zero, provided it is supported. -/
theorem all_characters {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (π : Measure X) [π.IsOpenPosMeasure] (f : X → ℝ) (hf : Continuous f)
    (hi : Integrable f π) (hn : ∀ x, 0 ≤ f x) (hz : ∫ x, f x ∂π = 0) :
    ∀ x, f x = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg hn hi).mp hz
  exact fun x => congrFun (Measure.eq_of_ae_eq he hf continuous_zero) x

#print axioms disagreement
#print axioms heat_symbol
#print axioms energy_interval
#print axioms shared_rounding
#print axioms quadratic_budget
#print axioms one_step
#print axioms recurrence
#print axioms antipodal
#print axioms exclude
#print axioms all_characters
end BinaryWindows
