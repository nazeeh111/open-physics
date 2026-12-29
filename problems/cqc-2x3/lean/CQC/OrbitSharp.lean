import CQC.OrbitRead

/-! The uniform coefficient cannot be improved at any positive d.
Two diagonal effects suffice, as do two messages. All probabilities
are expressed in a single, concrete two-by-two matrix basis. -/
noncomputable section
namespace CQC.Orbit
open Matrix Finset CQC.Cover.Physical CQC.Entropy
open scoped Matrix ComplexOrder
set_option maxHeartbeats 3000000

theorem information_sharp {d c : ℝ} (hd : 0 < d) (hu : d ≤ 1) (hc : c < rate d) :
    ∃ (M T : Fin 2 → Mat (Fin 2)) (p : Fin 2 → ℝ),
      (∀ i, (M i).PosSemidef) ∧ (∑ i, M i = 1) ∧
      MomentBound M d ∧ (∀ e, MomentBound M e → d ≤ e) ∧
      (∀ j, (T j).PosSemidef) ∧ (∀ j, trace (T j) = 1) ∧
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      c * (vonNeumann (∑ j, p j • T j) - ∑ j, p j * vonNeumann (T j)) <
      mutualBits (fun j i => p j * (trace (M i * T j)).re) := by
  obtain ⟨h,h'⟩ := rate_range hd hu
  obtain ⟨p,hp,hp',hi⟩ := rare h h' hc
  refine ⟨filterQ (rate d),letters,bitsLaw p,filter_psd h.le h',filter_sum _,
    filter_bound hd,fun _ => filter_minimal hd,fun j => (letters_valid j).1,
    fun j => (letters_valid j).2.1,valid_bits hp.le hp'.le,first_bits _,?_⟩
  rw [letters_charge hp.le hp'.le,letters_read,← mul_div_assoc]
  exact div_lt_div_of_pos_right hi (Real.log_pos (by norm_num : (1:ℝ) < 2))

theorem reference_formula (p : ℝ) :
    relativeBits (mixedBit 0) 1 (bitsLaw p) = -Real.log (1-p) / Real.log 2 := by
  rw [relativeBits,mixed_entropy le_rfl zero_le_one,binary_eq,Fin.sum_univ_two]
  simp [observed,coordinates,mixedBit,bitsLaw,diagonalQ,diagR,neg_div]

theorem read_formula (t p : ℝ) :
    classicalD (fun i => (trace (filterQ t i * mixedBit 0)).re)
      (fun i => (trace (filterQ t i * mixedBit p)).re) = -Real.log (1-t*p) := by
  rw [diagonal_filter,diagonal_filter,classicalD,Fin.sum_univ_two]
  simp [bitsLaw]

theorem relative_sharp {d c : ℝ} (hd : 0 < d) (hu : d ≤ 1) (h₀ : 0 ≤ c) (hc : c < rate d) :
    ∃ (T : Fin 2 → Mat (Fin 2)) (M N : Mat (Fin 2)) (U : Frame (Fin 2)) (l : Fin 2 → ℝ),
      (∀ i, (T i).PosSemidef) ∧ (∑ i, T i = 1) ∧
      MomentBound T d ∧ (∀ e, MomentBound T e → d ≤ e) ∧
      M.PosSemidef ∧ trace M = 1 ∧ N.PosSemidef ∧ trace N = 1 ∧
      Resolves N U l ∧ (∀ i, 0 < l i) ∧
      c * relativeBits M U l <
        classicalD (fun i => (trace (T i * M)).re) (fun i => (trace (T i * N)).re) /
          Real.log 2 := by
  obtain ⟨h,h'⟩ := rate_range hd hu
  obtain ⟨p,hp,hp',hi⟩ := rare_reference h h' h₀ hc
  refine ⟨filterQ (rate d),mixedBit 0,mixedBit p,1,bitsLaw p,filter_psd h.le h',
    filter_sum _,filter_bound hd,fun _ => filter_minimal hd,mixed_psd le_rfl zero_le_one,
    mixed_trace _,mixed_psd hp.le hp'.le,mixed_trace _,mixed_spectrum _,?_,?_⟩
  · intro i
    fin_cases i
    exact sub_pos.mpr hp'
    exact hp
  rw [reference_formula,read_formula,← mul_div_assoc]
  exact div_lt_div_of_pos_right hi (Real.log_pos (by norm_num : (1:ℝ) < 2))

end CQC.Orbit
#print axioms CQC.Orbit.information_sharp
#print axioms CQC.Orbit.reference_formula
#print axioms CQC.Orbit.read_formula
#print axioms CQC.Orbit.relative_sharp
