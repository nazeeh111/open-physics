import CQC.CoverReduction

/-! Ordering the two actual signed biases by changing only the
qubit labels. This handles arbitrary phases and leaves empty Born
columns in place. -/
noncomputable section
namespace CQC.Cover.Physical.Ordering
open Matrix Finset CQC.Entropy CQC.Cover.Boundary
open scoped Matrix ComplexOrder Kronecker

def perm : Equiv.Perm A := Equiv.swap 0 1

theorem perm_zero : perm 0 = 1 := by simp [perm]
theorem perm_one : perm 1 = 0 := by simp [perm]

def reorder (X : Frame A) (e : Equiv.Perm A) : Frame A := by
  let Y : Mat A := (X : Mat A).submatrix id e
  refine ⟨Y,?_,?_⟩
  · ext i j : 1
    have h := congrArg (fun T : Mat A => T (e i) (e j)) (isometry X)
    simp only [Y,star_eq_conjTranspose,Matrix.mul_apply,conjTranspose_apply,
      submatrix_apply,id_eq,Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq] at h ⊢
    exact h
  ext i j : 1
  have h := congrArg (fun T : Mat A => T i j) (onto X)
  simp only [Y,star_eq_conjTranspose,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq] at h ⊢
  rw [← Equiv.sum_comp e] at h
  exact h

def relabel (Q : Setting) (e : Equiv.Perm A) : Setting :=
  ⟨reorder Q.first e,Q.second⟩

theorem paired_relabel {Q R : Setting} (h : paired Q R) (e f : Equiv.Perm A) :
    paired (relabel Q e) (relabel R f) :=
  ⟨fun i j => h.1 (e i) (f j),h.2⟩

theorem table_relabel (Q : Setting) (e : Equiv.Perm A) (M : Mat AB) :
    bornTable (relabel Q e) M = fun i => bornTable Q M (e i) := by
  funext i j
  simp only [bornTable,tensor,relabel,reorder,Matrix.mul_apply,star_eq_conjTranspose,
    conjTranspose_apply,kronecker_apply,submatrix_apply,id_eq]
  rfl

theorem info_relabel (Q : Setting) (e : Equiv.Perm A) (M : Mat AB) :
    mutualBits (bornTable (relabel Q e) M) = mutualBits (bornTable Q M) := by
  let p := bornTable Q M
  have hf : entropy (firstMarg (fun i => p (e i))) = entropy (firstMarg p) := by
    unfold entropy firstMarg
    rw [← Equiv.sum_comp e (fun i => (∑ j, p i j) * Real.log (∑ j, p i j))]
  have hg : secondMarg (fun i => p (e i)) = secondMarg p := by
    funext j; exact Equiv.sum_comp e (fun i => p i j)
  have hj : (∑ i, entropy (p (e i))) = ∑ i, entropy (p i) :=
    Equiv.sum_comp e (fun i => entropy (p i))
  rw [table_relabel,mutualBits,mutualBits,information,information,hf,hg,hj]

theorem mean_flip (Q : Setting) (M : Mat AB) :
    mean (bornTable (relabel Q perm) M) = -mean (bornTable Q M) := by
  simp only [table_relabel,mean,perm_zero,perm_one,← sum_neg_distrib,neg_sub]

theorem var_flip (Q : Setting) (M : Mat AB) :
    variance (bornTable (relabel Q perm) M) = variance (bornTable Q M) := by
  rw [variance,mean_flip,neg_sq,table_relabel,variance]
  simp only [perm_zero,perm_one]
  refine congrArg (· - _) (sum_congr rfl fun j _ => ?_)
  rw [column,column,sub_sq_comm,add_comm (bornTable Q M 1 j)]

end CQC.Cover.Physical.Ordering
