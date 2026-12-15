import Battery.CycleChoice
import Battery.CycleSupport
import Battery.Comparison

/-! # Realizing the stronger lower bound at every locality at least two -/

noncomputable section
open Finset Matrix
open scoped Matrix.L2OpNorm

namespace Battery.Cycle

open Witness (Edge Aux)
variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem load_two (p : Edge ι) : Qubit.load starSet P p = 2 := by
  have hp : p.val.1 ≠ p.val.2 := p.property.ne
  have hs : (univ.filter fun j => p ∈ starSet j) = {p.val.1, p.val.2} := by
    ext j
    simp [mem_star, eq_comm]
  have hm (i : ι) : ‖P i‖ = 1 := Witness.norm_involution _ (P_star i) (P_square i)
  rw [Qubit.load, ← sum_filter, hs, sum_insert (by simpa using hp), sum_singleton, hm, hm]
  norm_num

variable (u : Assignment ι) [Nonempty ι]

include u in
theorem strength_two : Qubit.strength (starSet (ι := ι)) P = 2 := by
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨i⟩ : Nonempty ι := inferInstance
    exact ⟨u.edge i, load_two _⟩
  · rintro _ ⟨p, rfl⟩
    exact (load_two p).le

theorem effective_one : Qubit.effective (C u) = 1 := by
  unfold Qubit.effective
  simp_rw [active_eq, card_singleton]
  exact Finset.sup_const univ_nonempty 1

theorem denom : Qubit.denominator starSet P (C u) = 2 * Real.sqrt (Fintype.card ι) := by
  rw [Qubit.denominator, effective_one, strength_two u, charge_norm, Nat.cast_one, one_mul]

theorem positive : 0 < Qubit.denominator starSet P (C u) := by
  rw [denom]
  have hp : 0 < Fintype.card ι := Fintype.card_pos
  positivity

theorem exact_ratio : Qubit.ratio starSet P (C u) = Real.sqrt (Fintype.card ι) := by
  have hb : Qubit.extend (Aux ι) (∑ i : ι, P i) = ∑ i : ι, B i := by
    rw [map_sum]
    rfl
  unfold Qubit.ratio
  dsimp only
  rw [hb, comm_norm, div_eq_iff (positive u).ne', denom]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

include u in
theorem attains : Qubit.Attains (Fintype.card ι - 1) (Real.sqrt (Fintype.card ι)) := by
  rw [← exact_ratio u]
  exact Qubit.Attains.instance_of starSet P (C u) (fun j => (star_size j).le)
    B_on P_star (C_star u) (positive u)

theorem family (k : ℕ) (hk : 2 ≤ k) :
    Qubit.Attains k (Real.sqrt ((k : ℝ) + 1)) := by
  simpa using attains (cycle k hk)

end Battery.Cycle

namespace Battery.Qubit

theorem sharp_order_bounds {k : ℕ} (hk : 2 ≤ k) :
    max 2 (Real.sqrt ((k : ℝ) + 1)) ≤ F k ∧
      F k ≤ min (2 * ((k : ℝ) - 1 + 1 / k)) (30720 * Real.sqrt k) := by
  have hk' : 1 ≤ k := by omega
  have hb : BddAbove {x | Attains k x} :=
    ⟨30720 * Real.sqrt k, fun _ h => Attains.upper h hk'⟩
  have hl : Real.sqrt ((k : ℝ) + 1) ≤ F k := le_csSup hb (Cycle.family k hk)
  exact ⟨max_le ((le_max_left _ _).trans (pointwise hk').1) hl,
    le_min (refined_upper hk') (pointwise hk').2⟩

open Asymptotics Filter in
/-- The full statement of Theorem 1.1 in the accompanying paper. -/
theorem theorem_1_1 :
    F 1 = 2 ∧
    (∀ k : ℕ, 2 ≤ k → max 2 (Real.sqrt ((k : ℝ) + 1)) ≤ F k ∧
      F k ≤ min (2 * ((k : ℝ) - 1 + 1 / k)) (30720 * Real.sqrt k)) ∧
    F =Θ[atTop] (fun k : ℕ => Real.sqrt k) :=
  ⟨one, fun _ hk => sharp_order_bounds hk, order⟩

end Battery.Qubit
