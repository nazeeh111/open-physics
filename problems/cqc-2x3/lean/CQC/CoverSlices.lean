import CQC.CoverCoordinates

/-! Diagonalization of each conditional matrix inside the joint space.
An arbitrary indexing equivalence permits either party to be the label. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
def slab (e : J × K ≃ ι) (D : Frame ι) (M : Mat ι) (j : J) : Mat K :=
  (coordinates D M).submatrix (fun k => e (j,k)) (fun k => e (j,k))

omit [Fintype J] [DecidableEq J] [DecidableEq K] in
theorem slab_psd (e : J × K ≃ ι) (D : Frame ι) {M : Mat ι} (h : M.PosSemidef) (j : J) :
    (slab e D M j).PosSemidef := (coordinates_psd D h).submatrix _

/-- Rotate the K coordinates separately in each J block. -/
def grouped (e : J × K ≃ ι) (V : J → Frame K) : Mat ι :=
  fun a b => if (e.symm a).1 = (e.symm b).1 then
    (V (e.symm b).1 : Mat K) (e.symm a).2 (e.symm b).2 else 0

omit [Fintype J] [DecidableEq ι] [Fintype ι] in
theorem grouped_apply (e : J × K ≃ ι) (V : J → Frame K) (j j' : J) (i k : K) :
    grouped e V (e (j,i)) (e (j',k)) = if j = j' then (V j' : Mat K) i k else 0 := by
  simp [grouped]

theorem grouped_unitary (e : J × K ≃ ι) (V : J → Frame K) :
    star (grouped e V) * grouped e V = 1 := by
  ext a b : 1
  obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j',k⟩,rfl⟩ := e.surjective b
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [star_eq_conjTranspose,conjTranspose_apply,grouped_apply,Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, apply_ite (star : ℂ → ℂ), star_zero,
    ite_mul, zero_mul, mul_ite, mul_zero, sum_const_zero,
    sum_ite_eq', mem_univ, if_true]
  by_cases hj : j = j'
  · subst j'
    simpa [Matrix.mul_apply,Matrix.one_apply,star_eq_conjTranspose] using
      congrArg (fun L : Mat K => L i k) (isometry (V j))
  · simp [hj,Ne.symm hj]

def groupedFrame (e : J × K ≃ ι) (V : J → Frame K) : Frame ι :=
  ⟨grouped e V, Matrix.mem_unitaryGroup_iff'.mpr (grouped_unitary e V)⟩

def refinedFrame (e : J × K ≃ ι) (D : Frame ι) (V : J → Frame K) : Frame ι :=
  D * groupedFrame e V

theorem refined_transition (e : J × K ≃ ι) (D : Frame ι) (V : J → Frame K) :
    star (D : Mat ι) * (refinedFrame e D V : Mat ι) = grouped e V := by
  change star (D : Mat ι) * ((D : Mat ι) * grouped e V) = _
  rw [← Matrix.mul_assoc, isometry, one_mul]

theorem refined_block (e : J × K ≃ ι) (D : Frame ι) (V : J → Frame K)
    (M : Mat ι) (j : J) :
    slab e (refinedFrame e D V) M j = coordinates (V j) (slab e D M j) := by
  have hd : coordinates (refinedFrame e D V) M =
      star (grouped e V) * coordinates D M * grouped e V := by
    change star ((D : Mat ι) * grouped e V) * M * ((D : Mat ι) * grouped e V) = _
    rw [Matrix.star_mul]
    simp only [coordinates, Matrix.mul_assoc]
  ext i k : 1
  rw [slab,hd,submatrix_apply, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [grouped_apply, mul_ite, mul_zero, sum_const_zero, sum_ite_eq',
    mem_univ, if_true]
  conv_rhs => rw [coordinates, Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type, sum_comm, Matrix.mul_apply]
  simp only [star_eq_conjTranspose, conjTranspose_apply,grouped_apply, apply_ite (star : ℂ → ℂ),
    star_zero, ite_mul, zero_mul, sum_const_zero, sum_ite_eq',
    mem_univ, if_true, slab, submatrix_apply]

/-- The refined coordinates resolve each block and do not mix labels. -/
structure Adapted (e : J × K ≃ ι) (D W : Frame ι) (M : Mat ι) : Prop where
  sector : ∀ a b, (star (D : Mat ι) * (W : Mat ι)) a b ≠ 0 →
    (e.symm a).1 = (e.symm b).1
  diagonal : ∀ i k, (e.symm i).1 = (e.symm k).1 → i ≠ k → coordinates W M i k = 0

theorem block_frames (e : J × K ≃ ι) (D : Frame ι) {M : Mat ι} (h : M.PosSemidef) :
    ∃ W : Frame ι, Adapted e D W M ∧
      bits (observed W M) = ∑ j, vonNeumann (slab e D M j) := by
  choose V d hv _ using fun j => state_spectrum (slab_psd e D h j)
  let W := refinedFrame e D V
  have hk (j : J) (a b : K) :
      coordinates W M (e (j,a)) (e (j,b)) = diagR (d j) a b := by
    have he : slab e W M j = diagR (d j) :=
      (refined_block e D V M j).trans (hv j)
    exact congrArg (fun N : Mat K => N a b) he
  refine ⟨W, ⟨?_,?_⟩, ?_⟩
  · intro i k ht
    rw [refined_transition] at ht
    by_contra h0
    exact ht (by simp [grouped,h0])
  · intro i k
    obtain ⟨⟨j,a⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨j',b⟩,rfl⟩ := e.surjective k
    simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
      ne_eq]
    rintro rfl hn
    rw [hk,diagR,diagonal_apply_ne _ (fun eq => hn ⟨rfl,eq⟩)]
  · have he (j : J) (k : K) : observed W M (e (j,k)) = d j k := by
      rw [observed,hk,diagR,diagonal_apply_eq,Complex.ofReal_re]
    simp_rw [fun j => entropy_eq (slab_psd e D h j).isHermitian (hv j)]
    simp only [bits, entropy]
    rw [← e.sum_comp, Fintype.sum_prod_type, ← Finset.sum_div, sum_neg_distrib]
    simp_rw [he]

end CQC.Cover.Physical
