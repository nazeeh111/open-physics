import CQC.Holevo

/-! CQC for arbitrary pure states given in Schmidt form, allowing zero
Schmidt weights. The two local measurements can be arbitrary projective
bases. The index A parametrizes the complete basis on the smaller system,
and the larger system only needs an orthonormal family of that size. -/

noncomputable section
namespace CQC.Entropy
open Finset
open scoped InnerProductSpace

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open Classical in
def ray (e v : E) : E := if v = 0 then e else ((‖v‖ : ℂ)⁻¹) • v

theorem ray_norm {e : E} (he : ‖e‖ = 1) (v : E) : ‖ray e v‖ = 1 := by
  by_cases h : v = 0
  · simpa [ray,h] using he
  simp [ray,h,norm_smul,Complex.norm_real,Real.norm_eq_abs,inv_mul_cancel₀]

theorem ray_born (Q : OrthonormalBasis I ℂ E) (e v : E) (i : I) :
    born Q (fun _ : Unit => ray e v) (fun _ => ‖v‖^2) i = ‖⟪Q i,v⟫_ℂ‖^2 := by
  by_cases h : v = 0
  · simp [born,ray,h]
  have h1 := norm_ne_zero_iff.mpr h
  simp [born,ray,h,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  field_simp

theorem pure_ensemble [Nonempty A] (Q : OrthonormalBasis I ℂ E)
    (V : OrthonormalBasis A ℂ E) (v : J → E) :
    mutualBits (fun j i => ‖⟪Q i,v j⟫_ℂ‖^2) ≤
      bits (fun a => ∑ j, ‖⟪V a,v j⟫_ℂ‖^2) := by
  let a₀ : A := Classical.choice inferInstance
  let u (j : J) (_ : Unit) := ray (V a₀) (v j)
  let l (j : J) (_ : Unit) := ‖v j‖^2
  have hu : ∀ j, Orthonormal ℂ (u j) := by
    intro j
    exact ⟨fun _ => ray_norm (V.orthonormal.1 a₀) _,fun i k h => False.elim
      (h (Subsingleton.elim i k))⟩
  have hl : ∀ j a, 0 ≤ l j a := fun j _ => sq_nonneg _
  have hc : conditionalBits l = 0 := by
    simp [conditionalBits,bits,entropy,firstMarg,l]
  have ht : table Q u l = fun j i => ‖⟪Q i,v j⟫_ℂ‖^2 := by
    funext j i
    exact ray_born Q _ _ i
  have hm : avgDiag V u l = fun a => ∑ j, ‖⟪V a,v j⟫_ℂ‖^2 := by
    funext a
    exact sum_congr rfl fun j _ => ray_born V _ _ a
  simpa only [ht,hm,hc,sub_zero] using holevo Q V hu hl

/-- Vector on the smaller system after projecting the larger system onto
the outcome j. Its squared norm includes the probability of j. -/
def branch (V : OrthonormalBasis A ℂ E) (w : A → F) (l : A → ℝ)
    (R : OrthonormalBasis J ℂ F) (j : J) : E :=
  ∑ a, ((Real.sqrt (l a) : ℂ) * ⟪R j,w a⟫_ℂ) • V a

def schmidtTable (V : OrthonormalBasis A ℂ E) (w : A → F) (l : A → ℝ)
    (Q : OrthonormalBasis I ℂ E) (R : OrthonormalBasis J ℂ F) (j : J) (i : I) : ℝ :=
  ‖∑ a, (Real.sqrt (l a) : ℂ) * ⟪R j,w a⟫_ℂ * ⟪Q i,V a⟫_ℂ‖^2

theorem schmidt_branch (V : OrthonormalBasis A ℂ E) (w : A → F) (l : A → ℝ)
    (Q : OrthonormalBasis I ℂ E) (R : OrthonormalBasis J ℂ F) :
    schmidtTable V w l Q R = fun j i => ‖⟪Q i,branch V w l R j⟫_ℂ‖^2 := by
  funext j i
  simp only [schmidtTable,branch,inner_sum,inner_smul_right]

theorem schmidt_spectrum (V : OrthonormalBasis A ℂ E)
    {w : A → F} (hw : Orthonormal ℂ w) {l : A → ℝ} (hl : ∀ a, 0 ≤ l a)
    (R : OrthonormalBasis J ℂ F) (a : A) :
    ∑ j, ‖⟪V a,branch V w l R j⟫_ℂ‖^2 = l a := by
  unfold branch
  simp only [V.orthonormal.inner_right_fintype, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hl a)]
  rw [← mul_sum, R.sum_sq_norm_inner, hw.1, one_pow, mul_one]

theorem schmidt_mass (V : OrthonormalBasis A ℂ E)
    {w : A → F} (hw : Orthonormal ℂ w) {l : A → ℝ} (hl : ∀ a, 0 ≤ l a)
    (ht : ∑ a, l a = 1) (Q : OrthonormalBasis I ℂ E) (R : OrthonormalBasis J ℂ F) :
    ∑ j, ∑ i, schmidtTable V w l Q R j i = 1 := by
  rw [schmidt_branch]
  simp only [Q.sum_sq_norm_inner]
  simp_rw [← V.sum_sq_norm_inner (branch V w l R _)]
  rw [sum_comm]
  simp only [schmidt_spectrum V hw hl,ht]

theorem schmidt_information [Nonempty A] (V : OrthonormalBasis A ℂ E)
    {w : A → F} (hw : Orthonormal ℂ w) {l : A → ℝ} (hl : ∀ a, 0 ≤ l a)
    (Q : OrthonormalBasis I ℂ E) (R : OrthonormalBasis J ℂ F) :
    mutualBits (schmidtTable V w l Q R) ≤ bits l := by
  rw [schmidt_branch]
  simpa only [schmidt_spectrum V hw hl] using pure_ensemble Q V (branch V w l R)

/-- Pure-state CQC in spectral coordinates. The nonzero marginal spectra
are identical, and the joint spectrum has a single unit atom. -/
theorem pure_cqc [Nonempty A] (V : OrthonormalBasis A ℂ E)
    {w : A → F} (hw : Orthonormal ℂ w) {l : A → ℝ} (hl : ∀ a, 0 ≤ l a)
    (ht : ∑ a, l a = 1) (Q₁ Q₂ : OrthonormalBasis I ℂ E) (R₁ R₂ : OrthonormalBasis J ℂ F) :
    (∑ j, ∑ i, schmidtTable V w l Q₁ R₁ j i = 1) ∧
    (∑ j, ∑ i, schmidtTable V w l Q₂ R₂ j i = 1) ∧
    mutualBits (schmidtTable V w l Q₁ R₁) + mutualBits (schmidtTable V w l Q₂ R₂) ≤
      bits l + bits l - bits (fun _ : Unit => (1:ℝ)) := by
  refine ⟨schmidt_mass V hw hl ht Q₁ R₁,schmidt_mass V hw hl ht Q₂ R₂,?_⟩
  rw [show bits (fun _ : Unit => (1:ℝ)) = 0 by simp [bits, entropy],sub_zero]
  exact add_le_add (schmidt_information V hw hl Q₁ R₁) (schmidt_information V hw hl Q₂ R₂)

end CQC.Entropy
