import CQC.Fair
import CQC.RecoveryEnsemble

/-! Equality in the fair qubit ensemble estimate. We keep the probability
of each label inside the spectrum of its block. -/
noncomputable section
namespace CQC.Entropy.FairEquality
open Finset Equator
open scoped InnerProductSpace ComplexConjugate Classical

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {J K : Type*} [Fintype J] [Fintype K]

/-- A binary reference with nonzero off-diagonal entry forces the two
multipliers given by the equality condition to agree. -/
theorem common_factor {s t : ℝ} {a b : ℂ} (hb : b ≠ 0)
    (ha : a = (s : ℂ) * b ∧ a = (t : ℂ) * b) : s = t :=
  Complex.ofReal_injective (mul_right_cancel₀ hb (ha.1.symm.trans ha.2))

theorem constant_diag (X : Basis2 F) (U : Basis2 F) (m : Fin 2 → ℝ)
    (hd : born X U m 0 = born X U m 1)
    (h : Recovery.entry U m (X 0) (X 1) = 0) (Z : Basis2 F) :
    Recovery.entry U m (Z 0) (Z 1) = 0 := by
  have h' : entry U m (X 1) (X 0) = 0 := by
    have a : entry U m (X 0) (X 1) = 0 := h
    rw [entry_star, a, map_zero]
  have he : entry U m (X 0) (X 1) = 0 := h
  have expand_pair (v w : F) :
      entry U m v w =
        ⟪v,X 0⟫_ℂ * entry U m (X 0) (X 0) * ⟪X 0,w⟫_ℂ +
        ⟪v,X 0⟫_ℂ * entry U m (X 0) (X 1) * ⟪X 1,w⟫_ℂ +
        ⟪v,X 1⟫_ℂ * entry U m (X 1) (X 0) * ⟪X 0,w⟫_ℂ +
        ⟪v,X 1⟫_ℂ * entry U m (X 1) (X 1) * ⟪X 1,w⟫_ℂ := by
    simp only [entry, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← X.sum_inner_mul_inner v (U i), ← X.sum_inner_mul_inner (U i) w,
      Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  change entry U m _ _ = 0
  rw [expand_pair, he, h', entry_diag, entry_diag, hd]
  have hz := X.sum_inner_mul_inner (Z 0) (Z 1)
  rw [Fin.sum_univ_two, orthonormal_iff_ite.mp Z.orthonormal] at hz
  simp only [show (0 : Fin 2) ≠ 1 by decide, if_false] at hz
  linear_combination (born X U m 1 : ℂ) * hz

theorem uniform_output (X V : Basis2 F) (hV : ∀ i a, ‖⟪X i,V a⟫_ℂ‖^2 = 1/2)
    (m : Fin 2 → ℝ) (i : Fin 2) : born X V m i = (∑ k, m k)*(1/2) := by
  simp only [born, hV, ← sum_mul]

theorem correction_loss (X : Basis2 F) (U : J → OrthonormalBasis K ℂ F)
    (V : J → Basis2 F) (hV : ∀ j i a, ‖⟪X i,V j a⟫_ℂ‖^2 = 1/2)
    {u : J → K → ℝ} (hu : ∀ j a, 0 ≤ u j a)
    (hf : ∀ i, avgDiag X (fun j => U j) u i = 1/2) :
    let m := fun j => born (V j) (U j) (u j)
    (∑ j, (quantumD (U j) (V j) (u j) (m j) -
      classicalD (born X (U j) (u j)) (born X (V j) (m j)))) =
      (conditionalBits m - conditionalBits u - mutualBits (table X (fun j => U j) u)) *
        Real.log 2 := by
  intro m
  let p := fun a : J × Fin 2 => table X (fun j => U j) u a.1 a.2
  have hmass : firstMarg m = firstMarg u := by
    funext j
    exact born_sum (V j) (U j).orthonormal (u j)
  have hv (j : J) (i : Fin 2) : born X (V j) (m j) i = independent p (j,i) := by
    rw [independent, show grid p = table X (fun j => U j) u by rfl,
      table_first X (fun j => (U j).orthonormal)]
    change born X (V j) (m j) i = firstMarg u j * avgDiag X (fun j => U j) u i
    rw [hf, ← hmass]
    exact uniform_output X (V j) (hV j) (m j) i
  have hd : (∑ j, classicalD (born X (U j) (u j)) (born X (V j) (m j))) =
      information (table X (fun j => U j) u) := by
    refine Eq.trans ?_ (joint_relative (p := p)
      (fun a => born_nonneg X (U a.1) (hu a.1) a.2))
    simp only [classicalD, hv, Fintype.sum_prod_type]
    rfl
  have hq (j : J) : quantumD (U j) (V j) (u j) (m j) = entropy (m j) - entropy (u j) :=
    relative_pinching _ _ _
  rw [sum_sub_distrib, hd]
  simp only [hq, sum_sub_distrib, conditionalBits, hmass, mutualBits]
  field_simp [ne_of_gt (Real.log_pos (show (1:ℝ) < 2 by norm_num))]

theorem correction_saturation (X : Basis2 F) (U : J → OrthonormalBasis K ℂ F)
    (V : J → Basis2 F) (hV : ∀ j i a, ‖⟪X i,V j a⟫_ℂ‖^2 = 1/2)
    {u : J → K → ℝ} (hu : ∀ j a, 0 ≤ u j a)
    (hf : ∀ i, avgDiag X (fun j => U j) u i = 1/2)
    (he : conditionalBits (fun j => born (V j) (U j) (u j)) - conditionalBits u ≤
      mutualBits (table X (fun j => U j) u)) :
    ∀ j, let m := born (V j) (U j) (u j)
         quantumD (U j) (V j) (u j) m ≤ classicalD (born X (U j) (u j)) (born X (V j) m) := by
  let m := fun j => born (V j) (U j) (u j)
  let loss := fun j => quantumD (U j) (V j) (u j) (m j) -
    classicalD (born X (U j) (u j)) (born X (V j) (m j))
  have nn (j : J) : 0 ≤ loss j := sub_nonneg.mpr
    (measurement_dpi X (U j).orthonormal (V j) (hu j)
      (born_nonneg (V j) (U j) (hu j)) (Pinch.supports _ _ (hu j)))
  have hn : ∑ j, loss j ≤ 0 := (correction_loss X U V hV hu hf).trans_le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (Real.log_nonneg (by norm_num)))
  intro j
  exact sub_nonpos.mp ((single_le_sum (f := loss) (fun k _ => nn k) (mem_univ j)).trans hn)

end CQC.Entropy.FairEquality
