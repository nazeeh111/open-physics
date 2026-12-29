import CQC.OrbitRelative
import CQC.OrbitBinary
import Mathlib.Topology.Order.Monotone

/-! There is no need to supply an external estimate for the largest
second moment. The least Rayleigh bound is well defined on every POVM. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Entropy CQC.Cover.Physical
open scoped Matrix ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 2300000

variable {ι : Type*} [Fintype ι] {M : ι → Mat (Fin 2)}

def admissible (M : ι → Mat (Fin 2)) : Set ℝ := {d | 0 ≤ d ∧ MomentBound M d}

def parameter (M : ι → Mat (Fin 2)) := sInf (admissible M)

theorem unit_bound (he : ∀ i, (M i).PosSemidef) (hc : ∑ i, M i = 1) : MomentBound M 1 := by
  have ht : ∑ i, weight (M i) = 1 := by
    simp only [weight,Bloch.mass,← Finset.sum_div,← Complex.re_sum,← Matrix.trace_sum,hc]
    norm_num [trace,Fin.sum_univ_two]
  intro v
  conv_rhs => rw [← ht,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  have k := (abs_real_inner_le_norm (axisOf (M i)) v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (axis_short (he i)))
  exact mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) k 2) (show 0 ≤ weight (M i)
    from div_nonneg (Bloch.mass_nonneg (he i)) (by norm_num))

theorem least_parameter (he : ∀ i, (M i).PosSemidef) (hc : ∑ i, M i = 1) :
    IsLeast (admissible M) (parameter M) ∧ parameter M ≤ 1 := by
  have hi : (1:ℝ) ∈ admissible M := ⟨zero_le_one,unit_bound he hc⟩
  have b : BddBelow (admissible M) := ⟨0,fun _ hx => hx.1⟩
  have a : IsClosed (admissible M) := by
    have h : admissible M = Set.Ici 0 ∩ ⋂ v : V,
        {d : ℝ | ∑ i, weight (M i)*⟪axisOf (M i),v⟫^2 ≤ d*‖v‖^2} := by
      ext d
      simp only [admissible,MomentBound,Set.mem_setOf_eq,Set.mem_inter_iff,
        Set.mem_Ici,Set.mem_iInter]
    rw [h]
    exact isClosed_Ici.inter (isClosed_iInter fun v =>
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  exact ⟨⟨a.csInf_mem ⟨1,hi⟩ b,fun _ hx => csInf_le b hx⟩,csInf_le b hi⟩

theorem parameter_filter {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    parameter (filterQ (rate d)) = d := by
  obtain ⟨h,h'⟩ := rate_range hd hu
  have a := (least_parameter (filter_psd h.le h') (filter_sum _)).1
  exact le_antisymm (a.2 ⟨hd.le,filter_bound hd⟩) (filter_minimal hd a.1.2)

theorem information_rate {J : Type*} [Fintype J] {p : J → ℝ} {T : J → Mat (Fin 2)}
    (he : ∀ i, (M i).PosSemidef) (hc : ∑ i, M i = 1)
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hs : ∀ j, (T j).PosSemidef) (hn : ∀ j, trace (T j) = 1) :
    mutualBits (fun j i => p j * (trace (M i * T j)).re) ≤
    rate (parameter M) * (vonNeumann (∑ j, p j • T j) - ∑ j, p j * vonNeumann (T j)) := by
  obtain ⟨a,b⟩ := least_parameter he hc
  have x := contraction he hc a.1.1 b a.1.2 hp ht hs hn
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one a.1.1),
    mul_comm _ (1+parameter M)]
  exact x

theorem relative_rate {S T : Mat (Fin 2)} {U : Frame (Fin 2)} {l : Fin 2 → ℝ}
    (he : ∀ i, (M i).PosSemidef) (hc : ∑ i, M i = 1)
    (hs : S.PosSemidef) (ht : trace S = 1)
    (hn : T.PosSemidef) (hu : trace T = 1) (hf : Resolves T U l)
    (hl : ∀ i, 0 ≤ l i) (h : ∀ i, l i = 0 → observed U S i = 0) :
    classicalD (fun i => (trace (M i * S)).re)
      (fun i => (trace (M i * T)).re) / Real.log 2 ≤
    rate (parameter M) * relativeBits S U l := by
  obtain ⟨a,b⟩ := least_parameter he hc
  have x := relative_contraction he hc a.1.1 b a.1.2 hs ht hn hu hf hl h
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one a.1.1),
    mul_comm _ (1+parameter M)]
  exact x

end CQC.Orbit
#print axioms CQC.Orbit.unit_bound
#print axioms CQC.Orbit.least_parameter
#print axioms CQC.Orbit.parameter_filter
#print axioms CQC.Orbit.information_rate
#print axioms CQC.Orbit.relative_rate
