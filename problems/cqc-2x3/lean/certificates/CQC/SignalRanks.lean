import CQC.SignalTags

/-! The support of a mixture of two distinct pure rays. The cubic
identity controls the nonzero eigenvalues, with no need to divide by
an eigenvalue. This includes the double eigenvalue at 1/2. -/
noncomputable section
namespace CQC.TwoSignals
open Matrix Finset CQC.Cover.Physical
open scoped Matrix ComplexOrder Kronecker
set_option maxHeartbeats 6300000

theorem count_nonzero {ι : Type*} [Fintype ι] {l : ι → ℝ} {s : ℝ}
    (hs : s < 1) (ht : ∑ i, l i = 1) (ht2 : ∑ i, (l i)^2 = (1+s)/2)
    (h : ∀ i, (l i)^3 - (l i)^2 + (1-s)/4*l i = 0) :
    Fintype.card {i // l i ≠ 0} = 2 := by
  classical
  have term (i : ι) : l i - (l i)^2 = if l i ≠ 0 then (1-s)/4 else 0 := by
    by_cases hh : l i ≠ 0
    · rw [if_pos hh]
      apply mul_left_cancel₀ hh
      linear_combination -1 * h i
    simp [not_ne_iff.mp hh]
  have total : (∑ i, (l i - (l i)^2)) =
      ∑ i, if l i ≠ 0 then (1-s)/4 else 0 := sum_congr rfl fun i _ => term i
  rw [sum_sub_distrib, ht, ht2, ← sum_filter, sum_const, nsmul_eq_mul] at total
  have count : ((univ.filter (fun i => l i ≠ 0)).card : ℝ) = 2 := by
    apply mul_right_cancel₀ (show (1-s)/4 ≠ 0 by linarith only [hs])
    linarith only [total]
  rw [Fintype.card_subtype]
  exact_mod_cast count

theorem rank_from_cubic {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Mat ι} {s : ℝ}
    (hs : s < 1) (hM : M.IsHermitian)
    (ht : trace M = 1) (ht2 : trace (M*M) = (((1+s)/2 : ℝ) : ℂ))
    (h : M*M*M - M*M + ((1-s)/4 : ℝ) • M = 0) :
    M.rank = 2 := by
  let U := hM.eigenvectorUnitary
  let l := hM.eigenvalues
  have e : coordinates U M = diagR l := canonical hM
  have f : observed U M = l := observed_spectrum (canonical hM)
  have tr : ∑ i, l i = 1 := by
    rw [← f,observed_total,ht,Complex.one_re]
  have tr2 : ∑ i, (l i)^2 = (1+s)/2 := by
    have k := observed_total U (M*M)
    rw [ht2,Complex.ofReal_re] at k
    refine Eq.trans ?_ k
    refine sum_congr rfl fun i _ => ?_
    rw [observed,coordinates_mul,e,diagR,diagonal_mul_diagonal,diagonal_apply_eq]
    simp [sq]
  have roots (i : ι) : (l i)^3 - (l i)^2 + (1-s)/4*l i = 0 := by
    have m : coordinates U (M*M*M) - coordinates U (M*M) +
        ((1-s)/4 : ℝ) • coordinates U M = 0 := by
      have z := congrArg (coordinates U) h
      simpa only [coordinates, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_zero,Matrix.zero_mul] using z
    rw [coordinates_mul,coordinates_mul,e] at m
    have t := congrArg (fun A : Mat ι => A i i) m
    simp only [sub_apply,add_apply,zero_apply,diagR,diagonal_mul_diagonal,diagonal_apply_eq,
      Matrix.smul_apply,Complex.real_smul] at t
    apply Complex.ofReal_injective
    push_cast at t ⊢
    simp only [pow_succ,pow_zero,one_mul]
    exact t
  rw [hM.rank_eq_card_non_zero_eigs]
  exact count_nonzero hs tr tr2 roots

theorem mixed_rank {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Mat ι} {p q : ℝ}
    (h : Rays P Q q) (hp : 0 < p) (hr : p < 1) (hq : q < 1) :
    (mixture p P Q).rank = 2 := by
  have hm : (mixture p P Q).IsHermitian := by
    unfold IsHermitian mixture
    rw [conjTranspose_add,conjTranspose_smul,conjTranspose_smul,h.herm_left.eq,h.herm_right.eq]
    simp
  have hs : (2*p-1)^2 + 4*p*(1-p)*q < 1 := by
    have hpos := mul_pos (mul_pos hp (sub_pos.mpr hr)) (sub_pos.mpr hq)
    linarith only [hpos]
  exact rank_from_cubic hs hm (mixed_trace h p) (square_trace h p) (cubic h p)

/-- The labels force the product rays to be distinct even when the
two qubit rays coincide. The mixing probability must be interior. -/
theorem corner_rank {a b c d p y z : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hx : a^2+b^2+y^2 = 1) (hz : c^2+d^2+z^2 = 1) :
    (prepare a b c d p (y,z)).rank = 2 := by
  apply mixed_rank (product_rays (spin_rays hx hz) labels) hp hp'
  linarith only [(bounds hx hz).2]

end CQC.TwoSignals
#print axioms CQC.TwoSignals.count_nonzero
#print axioms CQC.TwoSignals.rank_from_cubic
#print axioms CQC.TwoSignals.mixed_rank
#print axioms CQC.TwoSignals.corner_rank
