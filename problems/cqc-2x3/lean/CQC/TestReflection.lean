import CQC.TestReadout

/-! Pinching in a binary partition is the average of a state and its
unitary reflection. We keep the off-diagonal quadratic term, with
the same normalization in the full matrix and in every compression. -/
noncomputable section
namespace CQC.Testing
open Matrix Finset Filter Topology CQC.Cover.Physical
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def reflectSign (g : ι → Fin 2) : Mat ι := diagonal (fun i => if g i = 0 then 1 else -1)

omit [Fintype ι] in
theorem reflect_star (g : ι → Fin 2) : star (reflectSign g) = reflectSign g := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    by_cases he : g i = 0 <;> simp [reflectSign,star_eq_conjTranspose,he]
  simp [reflectSign,star_eq_conjTranspose,diagonal_apply,h,Ne.symm h]

def reflection (g : ι → Fin 2) : Frame ι :=
  ⟨reflectSign g, Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [reflect_star,reflectSign,diagonal_mul_diagonal]
    ext i j : 1
    by_cases hi : g i = 0 <;> simp [diagonal_apply,Matrix.one_apply,hi])⟩

def erase (g : ι → Fin 2) (M : Mat ι) : Mat ι :=
  fun i j => if g i = g j then M i j else 0

theorem erase_reflected (g : ι → Fin 2) (M : Mat ι) :
    erase g M + -(M-erase g M) = coordinates (reflection g) M := by
  change _ = star (reflectSign g)*M*reflectSign g
  rw [reflect_star]
  ext i j : 1
  have hi : g i = 0 ∨ g i = 1 := by generalize g i = x; fin_cases x <;> decide
  have hj : g j = 0 ∨ g j = 1 := by generalize g j = x; fin_cases x <;> decide
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    simp [erase,reflectSign,Matrix.mul_diagonal,Matrix.diagonal_mul,hi,hj]

theorem frame_pd (U : Frame ι) {M : Mat ι} (h : M.PosDef) :
    (coordinates U M).PosDef :=
  h.conjTranspose_mul_mul_same (injective_from_normalization (M := 1)
    (by rw [Matrix.mul_one,isometry]))

omit [DecidableEq ι] in
theorem pd_of_double {X : Mat ι} (h : (X+X).PosDef) : X.PosDef := by
  have hx : X.IsHermitian := by
    have he := h.isHermitian.eq
    rw [conjTranspose_add] at he
    ext i j : 1
    have e := congrArg (fun M : Mat ι => M i j) he
    simp only [add_apply] at e
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    simpa only [two_mul] using e
  refine ⟨hx,fun v hv => ?_⟩
  have he := h.2 v hv
  rw [add_mulVec,dotProduct_add] at he
  rw [← two_mul] at he
  exact pos_of_mul_pos_right he (by norm_num)

theorem erase_pd (g : ι → Fin 2) {M : Mat ι} (h : M.PosDef) :
    (erase g M).PosDef := by
  apply pd_of_double
  have hp := h.add (frame_pd (reflection g) h)
  rw [← erase_reflected] at hp
  rwa [show M+(erase g M + -(M-erase g M)) = erase g M+erase g M by abel] at hp

def eraseLoss (g : ι → Fin 2) (M : Mat ι) :=
  Real.log 2 * (vonNeumann (erase g M)-vonNeumann M) -
    quadratic (erase g M) (M-erase g M)/2

theorem reflected_limit (g : ι → Fin 2) {M : Mat ι} (h : M.PosDef) :
    Tendsto (sumTests (erase g M) (M - erase g M)) atTop (𝓝 (eraseLoss g M)) := by
  have hc := erase_pd g h
  have hp : (erase g M+(M-erase g M)).PosDef := by
    rw [show erase g M+(M-erase g M) = M by abel]
    exact h
  have hm : (erase g M+ -(M-erase g M)).PosDef := by
    rw [erase_reflected]
    exact frame_pd _ h
  have he := representation hc hp hm (h.isHermitian.sub hc.isHermitian) (canonical hc.isHermitian)
  rw [loss,show erase g M+(M-erase g M) = M by abel,erase_reflected,entropy_coordinates _
    h.posSemidef,add_self_div_two] at he
  unfold eraseLoss
  rw [quadratic,dif_pos hc.isHermitian]
  exact he

theorem coords_id (M : Mat ι) : coordinates 1 M = M := by
  change star (1 : Mat ι)*M*1 = _
  simp

theorem reflected_blocks (e : B × Fin 2 ≃ AB) (g : AB → Fin 2) (he : ∀ j k, g (e (j,k)) = k)
    {M : Mat AB} (hm : M.PosDef) :
    (∑ j, eraseLoss id (slab e 1 M j)) ≤ eraseLoss g M := by
  have h1 (j : B) : slab e 1 (erase g M) j = erase id (slab e 1 M j) := by
    ext k l : 1
    simp only [slab,coords_id,submatrix_apply,erase,he,id_eq]
  have h2 (j : B) : slab e 1 (M-erase g M) j = slab e 1 M j - erase id (slab e 1 M j) := by
    rw [sub_eq_add_neg,slab_add,slab_neg,h1,sub_eq_add_neg]
  have hs := reflected_limit g hm
  have ht (j : B) (_ : j ∈ univ) := reflected_limit id (slab_pd e 1 hm j)
  refine le_of_tendsto_of_tendsto' (tendsto_finset_sum univ ht) hs ?_
  intro n
  have hh := block_sample e 1 (erase_pd g hm).isHermitian
    (hm.isHermitian.sub (erase_pd g hm).isHermitian) n
  simp_rw [h2,h1] at hh
  exact hh

end CQC.Testing
