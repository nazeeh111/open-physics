import CQC.CoverExchange
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The two spectral primitives for the symmetric sum. -/

noncomputable section
namespace CQC.Cover.Pencil
open Matrix Filter Set Topology MeasureTheory CQC.Cover.Physical
open scoped Matrix ComplexOrder ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C L : Mat ι}

def entropyWeight (t : ℝ) := 1/(1-t^2)
def entropyValue (t : ℝ) := -Real.log (1-t^2)/2
def squareValue (t : ℝ) := t^2/2

theorem square_weight : Weight (fun _ => 1) squareValue := by
  refine ⟨measurable_const,continuousOn_const,fun _ _ => zero_le_one,by simp [squareValue],?_⟩
  intro t _
  convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
  norm_num

theorem den_pos {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : 0 < 1-t^2 := by
  nlinarith only [ht.1,ht.2]

theorem entropy_weight : Weight entropyWeight entropyValue := by
  refine ⟨?_,?_,?_,by simp [entropyValue],?_⟩
  · exact measurable_const.div (measurable_const.sub (measurable_id.pow_const _))
  · exact continuousOn_const.div (by fun_prop) (fun _ ht => (den_pos ht).ne')
  · exact fun _ ht => (div_pos zero_lt_one (den_pos ⟨ht.1.le,ht.2⟩)).le
  intro t ht
  have e := (((hasDerivAt_id' t).pow 2).const_sub 1).log (den_pos ht).ne'
  convert e.neg.div_const 2 using 1
  unfold entropyWeight
  norm_num
  ring

theorem neg_resolves {l : ι → ℝ} {U : Frame ι}
    (e : Resolves L U l) : Resolves (-L) U (fun i => -l i) := by
  unfold Resolves at e ⊢
  rw [Matrix.mul_neg,Matrix.neg_mul,e]
  ext i j : 1
  simp only [diagR,Matrix.neg_apply,diagonal_apply,Complex.ofReal_neg]
  split <;> simp

theorem Pair.rows_eq (p : Pair C L) (s : ℝ) (V : ℝ → ℝ)
    (h0 : V 0 = 0) (he : ∀ t, V (-t) = V t) :
    p.rows V s = ∑ i, V ((twist_herm p.center p.herm s).eigenvalues i) := by
  let a := twist_herm p.center p.herm s
  let b := twist_herm p.center p.herm.neg s
  have h : Resolves (twist p.center (-L) s) a.eigenvectorUnitary
      (fun i => -a.eigenvalues i) := by
    rw [show twist p.center (-L) s = -twist p.center L s by
      rw [twist,twist,Matrix.mul_neg,Matrix.neg_mul]]
    exact neg_resolves (canonical a)
  have eq := spectral_sum (canonical b) h (fun t => V (max t 0))
  unfold rows row
  rw [eq,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change V (max (a.eigenvalues i) 0) + V (max (-a.eigenvalues i) 0) = V (a.eigenvalues i)
  rcases le_total 0 (a.eigenvalues i) with t|t
  · rw [max_eq_left t,max_eq_right (neg_nonpos.mpr t),h0,add_zero]
  rw [max_eq_right t,max_eq_left (neg_nonneg.mpr t),h0,zero_add,he]

theorem Pair.square_rows (p : Pair C L) (s : ℝ) : p.rows squareValue s =
    (∑ i, (twist_herm p.center p.herm s).eigenvalues i ^ 2)/2 := by
  rw [p.rows_eq s squareValue (by simp [squareValue]) (by simp [squareValue])]
  simp only [squareValue,Finset.sum_div]

theorem Pair.log_rows (p : Pair C L) (s : ℝ) : p.rows entropyValue s =
    -(∑ i, Real.log (1-(twist_herm p.center p.herm s).eigenvalues i ^ 2))/2 := by
  rw [p.rows_eq s entropyValue (by simp [entropyValue]) (by simp [entropyValue])]
  simp only [entropyValue,← Finset.sum_div,Finset.sum_neg_distrib]

end CQC.Cover.Pencil
