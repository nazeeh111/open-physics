import CQC.SpectralCQC

/-! Classical probability identities at the boundary of the simplex.
Both the qubit label and the qutrit readout can have unoccupied cells. -/

noncomputable section
open CQC.Hidden.Spectral CQC.Hidden.Weights CQC.Entropy

private def p : Fin 3 → ℝ := ![1/2,0,1/2]
private def u : Fin 3 → ℝ := ![1,0,-1]

example : mutualBits (binary p u) = 1 := by
  have hp : ∑ i, p i = 1 := by norm_num [p,Fin.sum_univ_succ]
  have hu : ∑ i, p i * u i = 0 := by norm_num [p,u,Fin.sum_univ_succ]
  rw [mutualBits,table_information hp hu]
  apply (div_eq_iff (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))).2
  norm_num [single,CQC.MomentLift.g,p,u,Fin.sum_univ_succ]
  ring

example : mutualBits (binary p (fun _ => 1)) = 0 := by
  have hp : ∑ i, p i = 1 := by norm_num [p,Fin.sum_univ_succ]
  have hu : ∑ i, p i * (fun _ : Fin 3 => (1 : ℝ)) i = 1 := by simpa using hp
  rw [mutualBits,table_information hp hu]
  simp only [single,← Finset.sum_mul,hp,one_mul,sub_self,zero_div]

end

#print axioms CQC.Hidden.Spectral.log_prod
#print axioms CQC.Hidden.Spectral.log_half
#print axioms CQC.Hidden.Spectral.binary_entropy
#print axioms CQC.Hidden.Spectral.first_binary
#print axioms CQC.Hidden.Spectral.second_binary
#print axioms CQC.Hidden.Spectral.sum_binary
#print axioms CQC.Hidden.Spectral.table_information
#print axioms CQC.Hidden.Spectral.sum_massPair
#print axioms CQC.Hidden.Spectral.qubit_information
#print axioms CQC.Hidden.Spectral.transverse
#print axioms CQC.Hidden.Spectral.grid_entropy
#print axioms CQC.Hidden.Spectral.pinch
#print axioms CQC.Hidden.Spectral.inputs
#print axioms CQC.Hidden.Spectral.paired_eq
#print axioms CQC.Hidden.Spectral.crossed_eq
#print axioms CQC.Hidden.Spectral.third_eq
#print axioms CQC.Hidden.Spectral.quantum_eq
#print axioms CQC.Hidden.Spectral.bounds_bits
#print axioms CQC.Hidden.Spectral.sign_bits
