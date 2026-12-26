import CQC.MatrixCenter

/-! Norm estimates in the same vector convention as the Jordan
product bound. The length is Euclidean, including for complex vectors. -/
noncomputable section
namespace CQC.Cover.Physical.Bloch
open Matrix Finset
open scoped Matrix ComplexOrder

def asVec (v : B → ℂ) : EuclideanSpace ℂ B := (WithLp.equiv 2 (B → ℂ)).symm v

def vecLen (v : B → ℂ) := ‖asVec v‖

theorem vec_square (v : B → ℂ) : vecLen v ^ 2 = ∑ j, ‖v j‖^2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : B => ℂ) (asVec v)

theorem vec_nonneg (v : B → ℂ) : 0 ≤ vecLen v := norm_nonneg _

theorem vec_inner (v : B → ℂ) : vecLen v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vec_square,dotProduct,Complex.re_sum]
  simp [Complex.star_def, Complex.mul_re, ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem vec_unitary {U : Mat B} (h : Uᴴ*U = 1) (v : B → ℂ) :
    vecLen (U *ᵥ v) = vecLen v := by
  have e : vecLen (U *ᵥ v)^2 = vecLen v ^ 2 := by
    rw [vec_inner,vec_inner,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]
  exact (sq_eq_sq₀ (vec_nonneg _) (vec_nonneg _)).mp e

structure Size (H : Mat B) (a : ℝ) : Prop where
  pos : 0 ≤ a
  bound : ∀ v : B → ℂ, vecLen (H *ᵥ v) ≤ a*vecLen v

namespace Size

variable {H K : Mat B} {a b : ℝ}

theorem squared (h : Size H a) : CentralMatrix.Bound H (a^2) := by
  intro v
  rw [← vec_square,← vec_square,← mul_pow]
  exact pow_le_pow_left₀ (vec_nonneg _) (h.bound _) 2

theorem weaken (h : Size H a) (hb : a ≤ b) : Size H b :=
  ⟨h.pos.trans hb,fun v => (h.bound v).trans (mul_le_mul_of_nonneg_right hb (vec_nonneg v))⟩

theorem add (h : Size H a) (k : Size K b) : Size (H+K) (a+b) := by
  refine ⟨add_nonneg h.pos k.pos,fun v => ?_⟩
  rw [add_mulVec,add_mul]
  exact le_trans (norm_add_le (asVec (H *ᵥ v)) (asVec (K *ᵥ v)))
    (add_le_add (h.bound v) (k.bound v))

theorem mul (h : Size H a) (k : Size K b) : Size (H*K) (a*b) := by
  refine ⟨mul_nonneg h.pos k.pos,fun v => ?_⟩
  rw [← mulVec_mulVec,mul_assoc]
  exact (h.bound _).trans (mul_le_mul_of_nonneg_left (k.bound v) h.pos)

theorem scale (h : Size H a) (t : ℝ) : Size (t • H) (|t| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.pos,fun v => ?_⟩
  rw [smul_mulVec_assoc,mul_assoc]
  have e : vecLen (t • (H *ᵥ v)) = |t| * vecLen (H *ᵥ v) := by
    change ‖t • (asVec (H *ᵥ v))‖ = _
    rw [norm_smul,Real.norm_eq_abs]
    rfl
  rw [e]
  exact mul_le_mul_of_nonneg_left (h.bound v) (abs_nonneg _)

theorem one : Size 1 1 := by
  exact ⟨zero_le_one,fun v => by rw [one_mulVec,one_mul]⟩

theorem unitary {U : Mat B} (h : Uᴴ*U = 1) : Size U 1 :=
  ⟨zero_le_one,fun v => by rw [vec_unitary h,one_mul]⟩

theorem diag {f : B → ℝ} (hf : ∀ j, |f j| ≤ 1) : Size (diagR f) 1 := by
  refine ⟨zero_le_one,fun v => ?_⟩
  rw [one_mul,← sq_le_sq₀ (vec_nonneg _) (vec_nonneg _),vec_square,vec_square]
  apply sum_le_sum
  intro j _
  rw [diagR,mulVec_diagonal,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf j)) 2

theorem likelihood_bound (Y : Frame B) {f : B → ℝ} (hf : ∀ j, |f j| ≤ 1) :
    Size (likelihood Y f) 1 := by
  have ha := unitary (isometry Y)
  have hb := unitary (U := (Y : Mat B)ᴴ) (by rw [conjTranspose_conjTranspose]; exact onto Y)
  simpa only [one_mul] using (ha.mul (diag hf)).mul hb

end Size
end CQC.Cover.Physical.Bloch
