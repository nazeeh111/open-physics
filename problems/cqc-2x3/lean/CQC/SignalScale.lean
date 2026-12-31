import CQC.CoverConditional
import CQC.FiberRank

/-! Scaling and the change of qutrit basis after a block measurement.
There are no inverses of density operators or their eigenvalues. -/
noncomputable section
namespace CQC.Signals
open Matrix CQC.Entropy CQC.Cover.Physical Finset
open scoped Matrix ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 4800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem positive_scale {M : Mat ι} (h : M.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (r • M).PosSemidef := by
  refine ⟨?_,fun v => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_smul,h.isHermitian.eq]
    simp
  rw [smul_mulVec_assoc,dotProduct_smul,Complex.real_smul]
  exact mul_nonneg (CQC.Lift.real_nn hr) (h.2 v)

theorem scaled_entropy {M : Mat ι} (hm : M.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    vonNeumann (r • M) =
      r*vonNeumann M - (trace M).re*(r*Real.log r)/Real.log 2 := by
  obtain ⟨U,l,h,_⟩ := state_spectrum hm
  have a : Resolves (r • M) U (fun i => r * l i) := by
    unfold Resolves at *
    rw [Matrix.mul_smul,Matrix.smul_mul,h]
    ext i j : 1
    by_cases e : i = j
    · subst j
      simp [diagR,Complex.real_smul]
    simp [diagR,diagonal_apply,e]
  have e : ∑ i, l i = (trace M).re := by
    rw [← observed_total U M,observed_spectrum h]
  rw [entropy_eq (positive_scale hm hr).isHermitian a,entropy_eq hm.isHermitian h]
  unfold bits entropy
  simp only [multiply_log r, sum_add_distrib, ← sum_mul, ← mul_sum, e]
  ring

noncomputable def eraseB (M : Mat AB) : Mat AB := fun i k => if i.2 = k.2 then M i k else 0

theorem eraseB_add (M N : Mat AB) : eraseB (M+N) = eraseB M + eraseB N := by
  ext i j : 1
  by_cases h : i.2 = j.2 <;> simp [eraseB,h]

theorem eraseB_pinch {M : Mat AB} (h : M.PosSemidef) :
    (eraseB M).PosSemidef ∧
    vonNeumann (eraseB M) = ∑ j, vonNeumann (slab colsAB 1 M j) := by
  have idc (L : Mat AB) : coordinates 1 L = L := by
    change star (1:Mat AB) * L * 1 = _
    simp
  have e := pinch_blocks (N := eraseB M) colsAB 1 h (by
    intro i j
    rw [idc,idc]
    rfl)
  exact ⟨pinched_psd h e.1,e.2⟩

theorem flat_slab (F : Frame B) (hf : ∀ i j, Complex.normSq ((F : Mat B) i j) = 1/3)
    (M : Mat AB) (j : B) :
    slab colsAB (basisPair ⟨1,F⟩) (eraseB M) j = (1/3:ℝ) • redA M := by
  ext i k : 1
  change (star (tensor ⟨1,F⟩) * eraseB M * tensor ⟨1,F⟩) (i,j) (k,j) = _
  rw [tensor_star]
  simp [tensor,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    eraseB,redA,Matrix.sum_apply,ite_mul,mul_ite,Complex.real_smul,Finset.mul_sum,
    Finset.sum_ite_irrel]
  refine sum_congr rfl fun b _ => ?_
  have hb : conj ((F : Mat B) b j) * (F : Mat B) b j = (3:ℂ)⁻¹ := by
    rw [mul_comm,Complex.mul_conj,hf]
    norm_num
  rw [← hb]
  ring

theorem transition {U V : Frame B} (h : unbiased U V) :
    ∃ F : Frame B, ∀ i j, Complex.normSq ((F : Mat B) i j) = 1/3 := by
  refine ⟨star U * V,fun i j => ?_⟩
  change Complex.normSq ((star (U:Mat B)*(V:Mat B)) i j) = 1/3
  simpa [B] using h i j

end CQC.Signals
#print axioms CQC.Signals.positive_scale
#print axioms CQC.Signals.scaled_entropy
#print axioms CQC.Signals.eraseB_pinch
#print axioms CQC.Signals.flat_slab
#print axioms CQC.Signals.transition
