import CQC.RecoveryEquality
import CQC.Holevo

/-! A quantitative Holevo bound and its equality condition, in bits.
The classical index can have any finite size.  The eigenvalues of each
conditional block include its probability. -/

noncomputable section
namespace CQC.Entropy.Recovery
open Finset
open scoped InnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

theorem ensemble_loss (Q : OrthonormalBasis I ℂ E) (V : OrthonormalBasis B ℂ E)
    (U : J → OrthonormalBasis A ℂ E) (l : J → A → ℝ)
    (hV : born Q V (avgDiag V (fun j => U j) l) = secondMarg (table Q (fun j => U j) l)) :
    let m := avgDiag V (fun j => U j) l
    let p := table Q (fun j => U j) l
    ∑ j, (quantumD (U j) V (l j) m - classicalD (p j) (born Q V m)) =
      (bits m - conditionalBits l - mutualBits p) * Real.log 2 := by
  intro m p
  have hc : (∑ j, classicalD (p j) (born Q V m)) =
      entropy (secondMarg p) - ∑ j, entropy (p j) := by
    have h : (∑ j, ∑ i, p j i * Real.log (secondMarg p i)) =
        ∑ i, secondMarg p i * Real.log (secondMarg p i) := by
      rw [sum_comm]
      simp only [← sum_mul]
      rfl
    rw [show born Q V m = secondMarg p from hV]
    simp only [classicalD, entropy, mul_sub, sum_sub_distrib, sum_neg_distrib]
    rw [h]
    ring
  have hq : (∑ j, quantumD (U j) V (l j) m) =
      entropy m - ∑ j, entropy (l j) := by
    have h : (∑ j, ∑ b, born V (U j) (l j) b * Real.log (m b)) =
        ∑ b, m b * Real.log (m b) := by
      rw [sum_comm]
      simp only [← sum_mul]
      rfl
    simp only [quantumD, entropy, sum_sub_distrib, sum_neg_distrib]
    rw [h]
    ring
  rw [sum_sub_distrib, hc, hq]
  have hm : firstMarg p = firstMarg l :=
    table_first Q (u := fun j => U j) (fun j => (U j).orthonormal) l
  unfold mutualBits information conditionalBits bits
  rw [hm]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  field_simp
  ring

theorem holevo_gain (Q : OrthonormalBasis I ℂ E) (V : OrthonormalBasis B ℂ E)
    (U : J → OrthonormalBasis A ℂ E) {l : J → A → ℝ} (hl : ∀ j a, 0 ≤ l j a)
    (hV : born Q V (avgDiag V (fun j => U j) l) = secondMarg (table Q (fun j => U j) l)) :
    let m := avgDiag V (fun j => U j) l
    let p := table Q (fun j => U j) l
    let r := fun j i => ratio (p j i) (born Q V m i)
    mutualBits p + ((2-Real.sqrt 2) / Real.log 2) *
      (∑ j, ∑ i, ∑ k, ‖root Q (U j) (l j) i k - (r j k:ℂ) * root Q V m i k‖^2)
      ≤ bits m - conditionalBits l := by
  intro m p r
  have hm : ∀ b, 0 ≤ m b := fun b => sum_nonneg fun j _ => born_nonneg V _ (hl j) b
  have he := sum_le_sum (s := (univ : Finset J)) fun j _ =>
    measured_gain Q (U j) V (hl j) hm (avg_support V (fun i => U i) hl j)
  have hi := le_trans he (le_of_eq (ensemble_loss Q V U l hV))
  rw [← mul_sum] at hi
  rw [add_comm, ← le_sub_iff_add_le, div_mul_eq_mul_div]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hi

theorem holevo_equality (Q : OrthonormalBasis I ℂ E) (V : OrthonormalBasis B ℂ E)
    (U : J → OrthonormalBasis A ℂ E) {l : J → A → ℝ} (hl : ∀ j a, 0 ≤ l j a)
    (hV : born Q V (avgDiag V (fun j => U j) l) = secondMarg (table Q (fun j => U j) l))
    (he : bits (avgDiag V (fun j => U j) l) - conditionalBits l ≤
      mutualBits (table Q (fun j => U j) l)) :
    let m := avgDiag V (fun j => U j) l
    let p := table Q (fun j => U j) l
    let f := fun j i => p j i / secondMarg p i
    ∀ j i k, entry (U j) (l j) (Q i) (Q k) = (f j i:ℂ) * entry V m (Q i) (Q k) ∧
      entry (U j) (l j) (Q i) (Q k) = (f j k:ℂ) * entry V m (Q i) (Q k) := by
  intro m p f j i k
  have hm : ∀ b, 0 ≤ m b := fun b => sum_nonneg fun a _ => born_nonneg V _ (hl a) b
  let D := fun a => quantumD (U a) V (l a) m - classicalD (p a) (born Q V m)
  have hn (a : J) : 0 ≤ D a := sub_nonneg.mpr
    (measurement_dpi Q (U a).orthonormal V (hl a) hm (avg_support V (fun i => U i) hl a))
  have hs : (∑ a, D a) ≤ 0 := by
    rw [show (∑ a, D a) = _ from ensemble_loss Q V U l hV]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (Real.log_nonneg (by norm_num))
  have hj : D j ≤ 0 := le_trans (single_le_sum (f := D) (fun a _ => hn a) (mem_univ j)) hs
  have h := measurement_equality Q (U j) V (hl j) hm (avg_support V (fun a => U a) hl j)
    (sub_nonpos.mp hj) i k
  unfold f
  rw [← show born Q V m = secondMarg p from hV]
  exact h

end CQC.Entropy.Recovery
