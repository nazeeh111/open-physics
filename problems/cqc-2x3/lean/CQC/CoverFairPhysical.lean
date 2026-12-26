import CQC.CoverErase

/-! The fair-readout bound and its saturation condition for the original
density matrix. The second party's bases need not be mutually unbiased. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Cover.Boundary

def opposite (Q R : Setting) : Setting := ⟨Q.first,R.second⟩

theorem gain_fair {Q R : Setting} {M : Mat AB} (hs : State M)
    (hp : unbiased R.first Q.first) (h0 : mean (bornTable Q M) = 0) :
    mutualBits (bornTable (opposite Q R) M) ≤
      (∑ j, vonNeumann (eraseAxis Q.first (condA R.second M j))) -
      ∑ j, vonNeumann (condA R.second M j) := by
  let D := opposite Q R
  let p := bornTable D M
  let q : B × A → ℝ := Function.uncurry (Function.swap p)
  let L := condA R.second M
  have hv (j : B) : observed Q.first (L j) = Function.swap p j := condA_table D M j
  have ht (j : B) : (trace (L j)).re = firstMarg (Function.swap p) j := by
    rw [← observed_total Q.first, hv]
    rfl
  have hu (i : A) : secondMarg (Function.swap p) i = 1/2 :=
    (congrFun (row_law D M) i).trans (uniform_law hs h0 i)
  have hp' : ∀ a, 0 ≤ q a := fun a => born_nonnegative D hs.1 a.2 a.1
  have hd (j : B) : observed Q.first (eraseAxis Q.first (L j)) =
      fun i => independent q (j,i) := by
    funext i
    rw [erase_uniform,ht,independent,show grid q = Function.swap p from rfl,hu]
    ring
  have h (j : B) := (pinched_information (condA_psd R.second hs.1 j)
    (erase_pinched hp (condA_psd R.second hs.1 j)) Q.first).1
  have s := Finset.sum_le_sum (s := (univ : Finset B)) (fun j _ => h j)
  change (∑ j, classicalD (observed Q.first (L j))
    (observed Q.first (eraseAxis Q.first (L j))) / Real.log 2) ≤ _ at s
  simp_rw [hd,hv] at s
  rw [← Finset.sum_div,Finset.sum_sub_distrib] at s
  have r := joint_relative hp'
  rw [classicalD,Fintype.sum_prod_type] at r
  rw [← information_swap,mutualBits]
  have he : information (Function.swap p) =
      ∑ j, classicalD (Function.swap p j) (fun i => independent q (j,i)) := r.symm
  rw [show bornTable (opposite Q R) M = p from rfl,he]
  exact s

/-- The residual information after erasing the fair component. -/
def residual (Q R : Setting) (M : Mat AB) : ℝ :=
  vonNeumann (redA M) + bits (observed R.second (redB M)) -
    ∑ j, vonNeumann (eraseAxis Q.first (condA R.second M j))

theorem fair_bounds {Q R : Setting} {M : Mat AB} (hs : State M)
    (hp : unbiased R.first Q.first) (h0 : mean (bornTable Q M) = 0) :
    mutualBits (bornTable R M) ≤ residual Q R M ∧
    qubitLabel Q.first M + residual Q R M ≤ quantum M := by
  constructor
  · have h := (ensemble_information
      (fun j => pinched_psd (condA_psd R.second hs.1 j)
        (erase_pinched hp (condA_psd R.second hs.1 j))) (redA_psd hs.1)
      (erased_total hs h0 R.second) R.first (Function.swap (bornTable R M))
      (fun j => (erase_other hp _).trans (condA_table R M j))).1
    rw [information_swap] at h
    rw [show firstMarg (Function.swap (bornTable R M)) = _ from col_law R M] at h
    exact h
  · have b : qubitLabel Q.first M + tritLabel R.second M -
      mutualBits (bornTable (opposite Q R) M) ≤ quantum M :=
      labels_gap (opposite Q R) hs.1
    unfold residual
    unfold tritLabel at b
    linarith only [b,gain_fair hs hp h0]

theorem fair_bound {Q R : Setting} {M : Mat AB} (hs : State M)
    (hp : unbiased R.first Q.first) (h0 : mean (bornTable Q M) = 0) :
    0 ≤ defect Q R M := by
  exact sub_nonneg.mpr ((add_le_add (qubit_measurement Q hs.1).1
    (fair_bounds hs hp h0).1).trans (fair_bounds hs hp h0).2)

theorem uniform_diagonal {Q : Setting} {M : Mat AB} (hs : State M)
    (h0 : mean (bornTable Q M) = 0)
    (h : Resolves (redA M) Q.first (observed Q.first (redA M))) (V : Frame A) :
    Resolves (redA M) V (observed V (redA M)) := by
  have he : diagR (observed Q.first (redA M)) = ((1/2:ℝ):ℂ) • (1 : Mat A) := by
    ext i j : 1
    by_cases h : i = j <;> simp [diagR,diagonal_apply,h,uniform_law hs h0,Matrix.one_apply]
  have ha : redA M = ((1/2:ℝ):ℂ) • (1 : Mat A) := by
    rw [← inFrame_coordinates Q.first (redA M), show coordinates Q.first (redA M) = _ from h,
      he,inFrame,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,onto]
  have hr : Resolves (redA M) V (observed Q.first (redA M)) := by
    rw [Resolves,he]
    conv_lhs => rw [ha]
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,isometry]
  rw [observed_spectrum hr]
  exact hr

theorem fair_saturation {Q R : Setting} {M : Mat AB} (hs : State M)
    (hp : unbiased R.first Q.first) (h0 : mean (bornTable Q M) = 0)
    (he : defect Q R M = 0) :
    M = productOfMarginals M ∨ Resolves (redA M) R.first (observed R.first (redA M)) := by
  have eq : quantum M = mutualBits (bornTable Q M) + mutualBits (bornTable R M) :=
    sub_eq_zero.mp he
  obtain ⟨_,hsum⟩ := fair_bounds hs hp h0
  have heq : residual Q R M ≤ mutualBits (bornTable R M) := by
    linarith only [eq,hsum,(qubit_measurement Q hs.1).1]
  have r := qubit_rigidity (Q := R) hs
    (fun j => pinched_psd (condA_psd R.second hs.1 j)
      (erase_pinched hp (condA_psd R.second hs.1 j)))
    (erased_total hs h0 R.second)
    (fun j => (erase_other hp _).trans (condA_table R M j)) heq
  rcases r with v|v
  · exact .inr v
  have ht : tritLabel Q.second M ≤ mutualBits (bornTable Q M) := by
    linarith only [eq,v,(quantum_domination Q hs.1).2]
  rcases qubit_rigidity hs (condA_psd Q.second hs.1) (condA_total Q.second M)
      (condA_table Q M) ht with e|e
  · exact .inr (uniform_diagonal hs h0 e R.first)
  · exact .inl ((subadditivity hs).2.mp (by rw [eq,v,e,add_zero]))

end CQC.Cover.Physical
