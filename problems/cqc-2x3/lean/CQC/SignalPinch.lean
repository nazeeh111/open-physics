import CQC.CoverMatrixPinch

/-! Monotonicity of a binary entropy difference when the same block
measurement is made on the two inputs. Inputs need only be positive
semidefinite. Their traces can be different and can be zero. -/
noncomputable section
namespace CQC.Signals
open Matrix CQC.Entropy CQC.Cover.Physical Finset CQC.Entropy.Pinch
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate
set_option maxHeartbeats 4400000

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι]
variable {M T S : Mat ι} {V R W D : Frame ι} {d : ι → ℝ}

def binary (M T : Mat ι) : ℝ := vonNeumann (M+T) - vonNeumann M - vonNeumann T

def pairing (V : Frame ι) (d : ι → ℝ) (M : Mat ι) :=
  ∑ i, observed V M i * Real.log (d i)

theorem observed_plus (V : Frame ι) (M T : Mat ι) (i : ι) :
    observed V (M+T) i = observed V M i + observed V T i := by
  simp [observed,coordinates,Matrix.mul_add,Matrix.add_mul]

theorem pairing_plus (V : Frame ι) (d : ι → ℝ) (M T : Mat ι) :
    pairing V d (M+T) = pairing V d M + pairing V d T := by
  simp only [pairing,observed_plus,add_mul,sum_add_distrib]

omit [DecidableEq ι] in
theorem energy_bits (l : ι → ℝ) :
    ∑ i, l i * Real.log (l i) = -(Real.log 2) * bits l := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold bits entropy
  field_simp

variable [Nonempty ι] {e : J × K ≃ ι}

theorem common_block (w : Adapted e D W M) (r : Adapted e D R S) {i j : ι}
    (h : ⟪frameONB R i, frameONB W j⟫_ℂ ≠ 0) :
    (e.symm i).1 = (e.symm j).1 := by
  by_contra hm
  apply h
  rw [← (frameONB D).sum_inner_mul_inner]
  refine sum_eq_zero fun k _ => ?_
  by_cases ha : ⟪frameONB R i,frameONB D k⟫_ℂ = 0
  · rw [ha,zero_mul]
  by_cases hb : ⟪frameONB D k,frameONB W j⟫_ℂ = 0
  · rw [hb,mul_zero]
  exact (hm ((r.index ha).symm.trans
    (w.sector k j (by rw [← frameONB_inner];exact hb)))).elim

theorem output_right (w : Adapted e D W M) (r : Adapted e D R S)
    (v : Resolves S V d) :
    Aligned (right (frameONB V) (frameONB R)) d (right (frameONB R) (frameONB W)) := by
  intro j i k hi hk hik
  have h₁ := common_block w r (i := i) (j := j) hi
  have h₂ := common_block w r (i := k) (j := j) hk
  have hz := r.diagonal i k (h₁.trans h₂.symm) hik
  rw [← spectral_entry v] at hz
  simp only [Pinch.col,Pinch.right,inner_conj_symm]
  exact hz

theorem output_left {U : Frame ι} {l : ι → ℝ}
    (w : Adapted e D W M) (r : Adapted e D R S)
    (u : Resolves M U l) :
    Aligned (left (frameONB U) (frameONB W)) l (left (frameONB W) (frameONB R)) := by
  intro i j k hj hk hjk
  have h₁ := common_block w r (i := i) (j := j) hj
  have h₂ := common_block w r (i := i) (j := k) hk
  have hz := w.diagonal k j (h₂.symm.trans h₁) (Ne.symm hjk)
  rw [← spectral_entry u] at hz
  simp only [Pinch.col,Pinch.left,inner_conj_symm]
  exact (sum_congr rfl (fun a _ => congrArg ((l a : ℂ) * ·) (mul_comm _ _))).trans hz

variable [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

theorem single_loss (hm : M.PosSemidef)
    (v : Resolves S V d) (hd : ∀ j, 0 ≤ d j)
    (r : Adapted e D R S) (hs : ∀ j, observed V M j ≤ d j) :
    Real.log 2 * (vonNeumann M - ∑ j, vonNeumann (slab e D M j)) ≤
    pairing R (observed R S) M - pairing V d M := by
  obtain ⟨U,l,u,hl⟩ := state_spectrum hm
  obtain ⟨W,w,b⟩ := block_frames e D hm
  have sup : Supported (frameONB U) (frameONB V) l d := by
    intro i j hi hj
    have h := Pinch.supports (frameONB U) (frameONB V) hl i j hi hj
    rw [born_observed u] at h
    exact h.trans_le (hs j)
  have aligned := output_left w r u
  have h := pinching_dpi (frameONB U) (frameONB V) (frameONB W) (frameONB R)
    hl hd sup aligned (output_right w r v)
  unfold quantumD at h
  rw [coarse _ _ _ aligned,born_observed u,born_observed u,born_observed u,
    born_observed v,energy_bits,energy_bits,b] at h
  rw [entropy_eq hm.isHermitian u]
  unfold pairing
  linarith only [h]

omit [Nonempty ι] [DecidableEq J] in
theorem gain_blocks (e : J × K ≃ ι) (D : Frame ι) (M T : Mat ι) :
    ∑ j, binary (slab e D M j) (slab e D T j) =
      (∑ j, vonNeumann (slab e D (M+T) j)) -
      (∑ j, vonNeumann (slab e D M j)) - ∑ j, vonNeumann (slab e D T j) := by
  have h (j : J) : slab e D (M+T) j = slab e D M j + slab e D T j := by
    ext x y : 1
    simp [slab,coordinates,Matrix.mul_add,Matrix.add_mul]
  simp only [binary,h,sum_sub_distrib]

theorem pinching (e : J × K ≃ ι) (D : Frame ι) (hm : M.PosSemidef) (ht : T.PosSemidef) :
    (∑ j, binary (slab e D M j) (slab e D T j)) ≤ binary M T := by
  obtain ⟨U,l,u,hl⟩ := state_spectrum (hm.add ht)
  obtain ⟨X,x,b⟩ := block_frames e D (hm.add ht)
  have a := single_loss hm u hl x (fun i => by
    rw [← observed_spectrum u, observed_plus]
    exact le_add_of_nonneg_right (observed_nonneg U ht i))
  have k := single_loss ht u hl x (fun i => by
    rw [← observed_spectrum u, observed_plus]
    exact le_add_of_nonneg_left (observed_nonneg U hm i))
  have c : pairing U l M + pairing U l T = -(Real.log 2) * vonNeumann (M+T) := by
    rw [← pairing_plus,pairing,observed_spectrum u,
      entropy_eq (hm.add ht).isHermitian u,energy_bits]
  have f : pairing X (observed X (M+T)) M + pairing X (observed X (M+T)) T =
      -(Real.log 2) * (∑ j, vonNeumann (slab e D (M+T) j)) := by
    rw [← pairing_plus,pairing,energy_bits,b]
  rw [gain_blocks e D M T,binary]
  apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith only [a,k,c,f]

end CQC.Signals
#print axioms CQC.Signals.common_block
#print axioms CQC.Signals.output_right
#print axioms CQC.Signals.output_left
#print axioms CQC.Signals.single_loss
#print axioms CQC.Signals.pinching
