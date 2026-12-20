import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Three consecutive readings with signed transfer differences.
The continuum input includes graph approximation, the restricted
spectral form and the matching limits of the recovered moments.
-/
noncomputable section
namespace AdjacentEnergy
open Filter MeasureTheory Set
open scoped Topology

def p (K c : ℝ) : ℝ := (1 - c / K^2) / 2

theorem coin_identity (x y : ℝ) :
    ((1+x)/2)*((1-y)/2)+((1-x)/2)*((1+y)/2) = (1-x*y)/2 := by ring

theorem readings {h K : ℝ} (hh : h ≠ 0) (hK : K ≠ 0) (u v w : ℝ) :
    2*K^2*(p K v - p K u)/h = (u-v)/h ∧
    2*K^2*(2*p K v - p K w - p K u)/h^2 = (u-2*v+w)/h^2 := by
  unfold p
  constructor <;> field_simp <;> ring

theorem derivative_test {h K : ℝ} (hh : h ≠ 0) (g a b c : ℝ) :
    g*(2*K^2*(b-a)/h) - 2*K^2*(2*b-c-a)/h^2 =
    (2*K^2/h^2)*((c-b)-(1-g*h)*(b-a)) := by field_simp; ring

theorem slope_square (z h : ℝ) : (1-2*z+z^2) / h^2 = ((1-z)/h)^2 := by
  rw [div_pow]
  ring

theorem negative {g E : ℝ} (h : E ∈ Ioo (0:ℝ) g) : E^2-g*E < 0 := by
  nlinarith [mul_pos h.1 (sub_pos.mpr h.2)]

/-- A cofinal enumeration of a single test at each cutoff. -/
theorem all_rows (N : ℕ → ℕ → ℕ) (cofinal : ∀ i, Tendsto (N i) atTop atTop)
    (s v w : ℕ → ℝ) (weights : ∀ i, 0 < w i) (hz : Tendsto s atTop (𝓝 0))
    (hm : ∀ i, Tendsto (s ∘ N i) atTop (𝓝 (w i * min 1 (max 0 (v i))))) :
    ∀ i, v i ≤ 0 := by
  intro i
  have e : w i * min 1 (max 0 (v i)) = 0 :=
    tendsto_nhds_unique (hm i) (hz.comp (cofinal i))
  by_contra! h
  have a : 0 < max 0 (v i) := lt_max_of_lt_right h
  exact (mul_pos (weights i) (lt_min zero_lt_one a)).ne' e

theorem pass_sign (a b : ℕ → ℝ) (g A B : ℝ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hz : Tendsto (fun n => max 0 (g*a n - b n)) atTop (𝓝 0)) :
    g*A ≤ B := by
  have hm : Tendsto (fun n => max 0 (g*a n - b n)) atTop (𝓝 (max 0 (g*A-B))) :=
    tendsto_const_nhds.max ((ha.const_mul g).sub hb)
  exact sub_nonpos.mp ((le_max_right 0 _).trans_eq (tendsto_nhds_unique hm hz))

/-- The energy forms need only converge on graph approximants. -/
theorem graph_sign {X D : Type*} (g : ℝ) (a b : X → ℝ) (s : D → X)
    (nonneg : ∀ j, g*a (s j) ≤ b (s j))
    (core : ∀ x, ∃ u : ℕ → D, Tendsto (fun n => a (s (u n))) atTop (𝓝 (a x)) ∧
      Tendsto (fun n => b (s (u n))) atTop (𝓝 (b x))) :
    ∀ x, g*a x ≤ b x := by
  intro x
  obtain ⟨u,ha,hb⟩ := core x
  exact le_of_tendsto_of_tendsto (ha.const_mul g) hb
    (Eventually.of_forall (fun n => nonneg (u n)))

/-- The low interval projection is zero on the ambient space. The map cut
gives a domain representative of the bounded-window spectral vector. -/
theorem no_low_spectrum {X D V : Type*} (g : ℝ) (a b : X → ℝ) (s : D → X)
    (nonneg : ∀ j, g*a (s j) ≤ b (s j))
    (core : ∀ x, ∃ u : ℕ → D, Tendsto (fun n => a (s (u n))) atTop (𝓝 (a x)) ∧
      Tendsto (fun n => b (s (u n))) atTop (𝓝 (b x)))
    (ν : V → Measure ℝ) [∀ v, IsFiniteMeasure (ν v)] (cut : V → X)
    (restrict_energy : ∀ v, g*a (cut v)-b (cut v) =
      ∫ E in Ioo (0:ℝ) g, E*(g-E) ∂(ν v)) :
    ∀ v, ν v (Ioo 0 g) = 0 := by
  intro v
  by_contra hn
  have hnn : ∀ᵐ z ∂ (ν v).restrict (Ioo (0:ℝ) g), 0 ≤ z*(g-z) := by
    filter_upwards [ae_restrict_mem (μ := ν v) measurableSet_Ioo] with z hz
    exact mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)
  have hcont : Continuous (fun z : ℝ => z*(g-z)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hint : IntegrableOn (fun z : ℝ => z*(g-z)) (Ioo (0:ℝ) g) (ν v) :=
    (hcont.continuousOn.integrableOn_compact (μ := ν v) isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hsupp : Ioo (0:ℝ) g ⊆ Function.support (fun z : ℝ => z*(g-z)) :=
    fun z hz => (mul_pos hz.1 (sub_pos.mpr hz.2)).ne'
  have hpos : 0 < (ν v).restrict (Ioo (0:ℝ) g)
      (Function.support (fun z : ℝ => z*(g-z))) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsupp)
    simpa [Measure.restrict_apply measurableSet_Ioo] using (pos_iff_ne_zero.mpr hn)
  have hstrict := (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr hpos
  rw [← restrict_energy v] at hstrict
  exact (not_lt_of_ge (graph_sign g a b s nonneg core (cut v))) (sub_pos.mp hstrict)

theorem least_squares {L E : ℝ} (hl : 0 ≤ L) (he : 0 ≤ E) (x y : ℝ) :
    (x-y)^2 + L*E*x^2 =
    (1+L*E)*(x-y/(1+L*E))^2 + L*E*y^2/(1+L*E) := by
  have h : 0 < 1+L*E := by positivity
  field_simp
  ring

#print axioms coin_identity
#print axioms readings
#print axioms derivative_test
#print axioms slope_square
#print axioms negative
#print axioms all_rows
#print axioms pass_sign
#print axioms graph_sign
#print axioms no_low_spectrum
#print axioms least_squares
end AdjacentEnergy
