import CQC.AxisRigidity

/-! In the equality case the mean is diagonal in the complementary
frame or neither readout carries information about the label. -/

noncomputable section
namespace CQC.Entropy.FairEquality
open Finset Equator
open scoped InnerProductSpace ComplexConjugate Classical
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {J K S : Type*} [Fintype J] [Fintype K] [Fintype S]

theorem fair_rigidity (X Z : Basis2 F) (T : OrthonormalBasis S ℂ F)
    (U : J → OrthonormalBasis K ℂ F) {u : J → K → ℝ}
    (hu : ∀ j a, 0 ≤ u j a) (hm : ∀ i k, ‖⟪X i,Z k⟫_ℂ‖^2 = 1/2)
    (hf : ∀ i, avgDiag X (fun j => U j) u i = 1/2)
    (fit : born Z T (avgDiag T (fun j => U j) u) = secondMarg (table Z (fun j => U j) u))
    (he : bits (avgDiag T (fun j => U j) u) - conditionalBits u ≤
      mutualBits (table X (fun j => U j) u) + mutualBits (table Z (fun j => U j) u)) :
    Recovery.entry T (avgDiag T (fun j => U j) u) (Z 0) (Z 1) = 0 ∨
      (mutualBits (table X (fun j => U j) u) = 0 ∧ mutualBits (table Z (fun j => U j) u) = 0) := by
  by_cases cross : Recovery.entry T (avgDiag T (fun j => U j) u) (Z 0) (Z 1) = 0
  · exact .inl cross
  choose V hV hv using fun j => dephase X (U j) (u j)
  let v := fun j a => V j a
  let m := fun j => born (V j) (U j) (u j)
  have hz : table Z v m = table Z (fun j => U j) u := by
    funext j i
    apply Complex.ofReal_injective
    have h := hv j (Z i)
    rw [entry_diag,entry_diag,← norm_eq,← norm_eq,hm,hm,sub_self,mul_zero,sub_zero] at h
    exact h
  have hs : avgDiag T v m = avgDiag T (fun j => U j) u := by
    funext i
    apply Complex.ofReal_injective
    have h := congrArg (fun g : J → ℂ => ∑ j, g j) (funext fun j => hv j (T i))
    simp only [entry_diag,sum_sub_distrib,← sum_mul,← sum_div,← Complex.ofReal_sum] at h
    have ha (k : Fin 2) : (∑ j, born X (U j) (u j) k) = 1/2 := hf k
    rw [ha,ha,sub_self,zero_div,zero_mul,sub_zero] at h
    exact h
  have a : mutualBits (table X (fun j => U j) u) ≤ conditionalBits m - conditionalBits u :=
    entropy_balance X (fun j => (U j).orthonormal) V hV hu hf
  have b : mutualBits (table Z v m) ≤ bits (avgDiag T v m) - conditionalBits m :=
    holevo Z T (fun j => (V j).orthonormal) (fun j => born_nonneg (V j) (U j) (hu j))
  rw [← hs,← hz] at he
  right
  rw [← hz]
  exact two_measurements X Z U V T hu hV hf
    (show born Z T (avgDiag T v m) = secondMarg (table Z v m) by rw [hs,hz,fit])
    (show Recovery.entry T (avgDiag T v m) _ _ ≠ 0 by rw [hs]; exact cross)
    (by linarith only [he,b]) (by linarith only [he,a])

end CQC.Entropy.FairEquality
