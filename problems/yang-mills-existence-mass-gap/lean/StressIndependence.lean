import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
The positive series in "Spacelike tensor products from local momentum charges".
After the shell estimate, shift the shell index by one so h(0) corresponds
to the first interval just above the reference scale. The hypotheses are
numerical inequalities, with no assumed field-theoretic constructions.
-/

noncomputable section
namespace StressIndependence

/-- The one-sided geometric convolution has norm at most two on
nonnegative summable sequences, with the tail convention used for q. -/
theorem geometric_tail {h : ℕ → ℝ} (hp : ∀ n, 0 ≤ h n) (hs : Summable h) :
    Summable (fun n : ℕ => ∑' k : ℕ, (1/2:ℝ)^k * h (n+k)) ∧
      (∑' n : ℕ, ∑' k : ℕ, (1/2:ℝ)^k * h (n+k)) ≤ 2 * ∑' n, h n := by
  let F : ℕ → ℕ → ℝ := fun k n => (1/2:ℝ)^k * h (n+k)
  have ht (k : ℕ) : Summable (fun n => h (n+k)) := (summable_nat_add_iff k).mpr hs
  have hb (k : ℕ) : (∑' n, h (n+k)) ≤ ∑' n, h n :=
    (ht k).tsum_le_tsum_of_inj (fun n => n+k) (fun _ _ e => Nat.add_right_cancel e)
      (fun n _ => hp n) (fun _ => le_rfl) hs
  have hn (k n : ℕ) : 0 ≤ F k n := mul_nonneg (by positivity) (hp _)
  have hg : Summable (fun k : ℕ => (1/2:ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hc (k : ℕ) : (∑' n, F k n) ≤ (1/2:ℝ)^k * ∑' n, h n := by
    unfold F
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hb k) (by positivity)
  have hrow : Summable (fun k => ∑' n, F k n) :=
    (hg.mul_right (∑' n, h n)).of_nonneg_of_le (fun k => tsum_nonneg (hn k)) hc
  have hall : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry F)
      (fun p => hn p.1 p.2)).mpr ⟨?_, hrow⟩
    exact fun k => (ht k).mul_left ((1/2:ℝ)^k)
  constructor
  · have hm := hall.comp_injective (i := Prod.swap) (by
      intro p q e
      simpa using congrArg Prod.swap e)
    exact hm.prod
  · change (∑' n, ∑' k, F k n) ≤ _
    rw [hall.tsum_comm]
    refine (hrow.tsum_le_tsum hc (hg.mul_right _)).trans ?_
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

/-- Finite shell square-root mass implies summability of the quantities
bounding the logarithmic variation of the vacuum state. -/
theorem charge_summable {h q : ℕ → ℝ}
    (hp : ∀ n, 0 ≤ h n) (hs : Summable h) (hq : ∀ n, 0 ≤ q n)
    (hu : ∀ n, q n ≤ 2 * (∑' k : ℕ, (1/2:ℝ)^k * h (n+k))) :
    Summable q ∧ (∑' n, q n) ≤ 4 * ∑' n, h n := by
  obtain ⟨hx, hy⟩ := geometric_tail hp hs
  have hh := hx.mul_left 2
  have hs' := hh.of_nonneg_of_le hq hu
  refine ⟨hs', (hs'.tsum_le_tsum hu hh).trans ?_⟩
  rw [tsum_mul_left]
  linarith only [hy]

/-- The infrared contribution to a two-operator vacuum commutator. -/
theorem band_pair {a b c r s t : ℝ} (hc : 0 ≤ c)
    (ha : a ≤ 2*r*s) (hb : b ≤ 2*r*s) (h : t ≤ c*a + b*c) :
    t ≤ 4*r*s*c := by
  linarith only [h, mul_le_mul_of_nonneg_left ha hc, mul_le_mul_of_nonneg_left hb hc]

#print axioms geometric_tail
#print axioms charge_summable
#print axioms band_pair

end StressIndependence
