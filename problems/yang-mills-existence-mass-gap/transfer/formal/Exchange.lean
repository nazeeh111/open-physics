import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-! Finite algebra of the spatial half-period test and of the
obstruction to exchanging links in pairs. The torus geometry, the
analytic propagation and the Wilson probability bounds are separate. -/

open Finset
namespace YangMills.Exchange
variable {ι : Type*}

/-- The disagreement of a proposed binary connection with measured data. -/
def cost (s : Finset ι) (r x : ι → Bool) : ℕ :=
  ∑ i ∈ s, if r i = x i then 0 else 1

/-- Flip the connection along one dual circuit. -/
def flip [DecidableEq ι] (c : Finset ι) (x : ι → Bool) (i : ι) :=
  if i ∈ c then !(x i) else x i

/-- The geometric input is a circuit in the difference of two flat
connections. Correcting that circuit is an admissible competitor. -/
theorem half [DecidableEq ι] (s c : Finset ι) (hc : c ⊆ s)
    (r x y : ι → Bool) (diff : ∀ i ∈ c, x i ≠ y i)
    (best : cost s r x ≤ cost s r (flip c x)) :
    c.card ≤ 2 * cost c r y := by
  have split (f : ι → Bool) : cost s r f = cost (s \ c) r f + cost c r f := by
    unfold cost
    rw [sum_sdiff hc]
  have same : cost (s \ c) r (flip c x) = cost (s \ c) r x := by
    refine sum_congr rfl fun i hi => ?_
    rw [flip, if_neg (mem_sdiff.mp hi).2]
  have onC (i : ι) (hi : i ∈ c) : flip c x i = y i := by
    have h := diff i hi
    rw [flip, if_pos hi]
    cases hx : x i <;> cases hy : y i <;> simp_all
  have eq : cost c r (flip c x) = cost c r y := by
    exact sum_congr rfl fun i hi => by rw [onC i hi]
  have total : cost c r x + cost c r y = c.card := by
    unfold cost
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ c, (1 : ℕ) := by
        refine sum_congr rfl fun i hi => ?_
        have h := diff i hi
        cases hx : x i <;> cases hy : y i <;> cases hr : r i <;> simp_all
      _ = _ := by simp
  rw [split, split (flip c x), same, eq] at best
  omega

/-- Any common submeasure assigns at most the two classification errors
in total. Masses are unnormalized and the two rows can have unequal sums. -/
theorem overlap (s : Finset ι) (a b m : ι → ℝ) (classify : ι → Bool)
    (ha : ∀ i ∈ s, m i ≤ a i) (hb : ∀ i ∈ s, m i ≤ b i) :
    ∑ i ∈ s, m i ≤ (∑ i ∈ s, if classify i then a i else 0) +
                    ∑ i ∈ s, if classify i then 0 else b i := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  cases classify i
  · simpa using hb i hi
  · simpa using ha i hi

/-- The loss of affinity of two amplitudes after an involution is at
most the variation distance of their squares. -/
theorem affinity (s : Finset ι) (f h : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hh : ∀ i, 0 ≤ h i) (a : ∑ i ∈ s, f i ^ 2 = 1)
    (b : ∑ i ∈ s, h i ^ 2 = 1) :
    2 * (1 - ∑ i ∈ s, f i * h i) ≤ ∑ i ∈ s, |f i ^ 2 - h i ^ 2| := by
  have aux : ∑ i ∈ s, (f i^2 + h i^2 - 2 * (f i * h i)) ≤
      ∑ i ∈ s, |f i^2 - h i^2| := by
    refine sum_le_sum fun i _ => ?_
    rcases le_total (h i) (f i) with k|k
    · nlinarith only [le_abs_self (f i^2 - h i^2),mul_le_mul_of_nonneg_right k (hh i)]
    · nlinarith only [neg_le_abs (f i^2 - h i^2),mul_le_mul_of_nonneg_right k (hf i)]
  rw [sum_sub_distrib, sum_add_distrib, a, b, ← mul_sum] at aux
  linarith only [aux]

/-- A rotation on the first lift, followed by its inverse on the other
lift on one edge, has a commutator supported on the first lift alone. -/
theorem localized {G : Type*} [Group G] (g h x y : G) :
    (g * (h * (g⁻¹ * (h⁻¹ * x))), h⁻¹ * (h * y)) =
      ((g * h * g⁻¹ * h⁻¹) * x, y) := by
  apply Prod.ext <;> simp only [Prod.fst, Prod.snd] <;> group

#print axioms half
#print axioms overlap
#print axioms affinity
#print axioms localized
end YangMills.Exchange
