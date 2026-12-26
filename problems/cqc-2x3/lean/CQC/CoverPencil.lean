import CQC.CoverScale

/-! Two ways of counting the positive eigenvalues of a Hermitian pencil. -/

noncomputable section
namespace CQC.Cover.Pencil
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C L : Mat ι}

def twist (hc : C.PosDef) (L : Mat ι) (s : ℝ) :=
  (normal hc s)ᴴ * L * normal hc s

theorem twist_herm (hc : C.PosDef) (hl : L.IsHermitian) (s : ℝ) :
    (twist hc L s).IsHermitian := by
  unfold twist IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,hl.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- This function is measured in the two orders of integration. -/
def layer (C L : Mat ι) (s t : ℝ) :=
  count (L - t • C - (t*s) • (1 : Mat ι))

theorem column_count (hc : C.PosDef) (hl : L.IsHermitian) (s t : ℝ) :
    layer C L s t =
      ∑ i, if t*s < (herm_shift hl hc.1 t).eigenvalues i then 1 else 0 :=
  count_shift (herm_shift hl hc.1 t) (t*s)

theorem row_count (hc : C.PosDef) (hl : L.IsHermitian) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    layer C L s t = ∑ i, if t < (twist_herm hc hl s).eigenvalues i then 1 else 0 := by
  obtain ⟨T,hT⟩ := normal_inverse hc hs
  rw [layer,← count_shift]
  have e : L - t • C - (t*s) • (1 : Mat ι) = L - t • shifted C s := by
    rw [shifted,smul_add,smul_smul,sub_add_eq_sub_sub]
  rw [e]
  symm
  apply congruent (herm_shift hl (shifted_herm hc.1 s) t)
    (herm_shift (twist_herm hc hl s) isHermitian_one t) hT
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,normalize hc hs]
  rfl

theorem twist_sub (hc : C.PosDef) {s : ℝ} (hs : 0 ≤ s) (L : Mat ι) :
    (normal hc s)ᴴ * shifted (C-L) s * normal hc s = 1 - twist hc L s := by
  have h : shifted (C-L) s = shifted C s - L := by rw [shifted,shifted,sub_add_eq_add_sub]
  rw [h,Matrix.mul_sub,Matrix.sub_mul,normalize hc hs,twist]

theorem twist_lt (hc : C.PosDef) (hl : L.IsHermitian) (he : (C-L).PosDef)
    {s : ℝ} (hs : 0 ≤ s) (i : ι) : (twist_herm hc hl s).eigenvalues i < 1 := by
  obtain ⟨T,hT⟩ := normal_inverse hc hs
  have hi : Function.Injective (normal hc s).mulVec := by
    intro x y e
    have hh := congrArg (fun v => T *ᵥ v) e
    simpa only [mulVec_mulVec,mul_eq_one_comm.mp hT,one_mulVec] using hh
  have hp := (shifted_pd he hs).conjTranspose_mul_mul_same hi
  rw [twist_sub hc hs] at hp
  let hB := twist_herm hc hl s
  let U := hB.eigenvectorUnitary
  have hu : Function.Injective (U : Mat ι).mulVec :=
    mulVec_injective_of_isUnit ⟨⟨_,_,onto U,isometry U⟩,rfl⟩
  have h := hp.conjTranspose_mul_mul_same hu
  have d := canonical hB
  change star (U : Mat ι) * twist hc L s * (U : Mat ι) = _ at d
  rw [← star_eq_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,isometry,d] at h
  have p := h.2 (Pi.single i 1) (by intro e;simpa using congrFun e i)
  have q := (Complex.pos_iff.mp p).1
  simpa [dotProduct,Pi.single_apply,diagR,Matrix.mulVec,sub_pos] using q

end CQC.Cover.Pencil
