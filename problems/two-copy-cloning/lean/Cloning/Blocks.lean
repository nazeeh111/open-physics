import Cloning.Cubic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination

/-! Parts of the block-permutation argument, over the realification of the
private Hilbert spaces. Enumeration and the construction of the pairing
from the local responses are separate from this file. -/
namespace Cloning.Blocks
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two entries of 16 times the endpoint inverse, without division. -/
theorem inverse {s : ℝ} (hs : Root s) :
    s*(s-2) - (s^2-2*s-16) = 16 ∧ s*(s^2-2*s-16) - (s-2) = 0 := by
  constructor
  · ring
  · have h := hs.zero
    unfold poly at h
    linarith only [h]

/-- The endpoint maximization in the direct sum of two real Hilbert spaces.
The inverse equations specify the maximizers. -/
theorem endpoints {s : ℝ} (hs : Root s) (u v x y a b : E)
    (hx : a = s • x - y) (hy : b = s • y - x) :
    2*(⟪u,a⟫+⟪v,b⟫) + 2*⟪u,v⟫ - s*(‖u‖^2+‖v‖^2)
      ≤ ⟪x,a⟫+⟪y,b⟫ := by
  have hm := mul_nonneg (show 0 ≤ s-1 by linarith [hs.lo])
    (add_nonneg (sq_nonneg ‖u-x‖) (sq_nonneg ‖v-y‖))
  have hz := sq_nonneg ‖(u-x)-(v-y)‖
  subst a
  subst b
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at hm hz ⊢
  rw [real_inner_comm v x] at hz
  rw [real_inner_comm x y]
  linarith only [hm,hz]

/-- The cancelling scalar includes the positive part of an entire squared
norm difference. -/
def charge (d o h : ℝ) (z w : E) : ℝ :=
  d * ‖z‖^2 + o * ⟪z,w⟫ + h * max (‖z‖^2 - 3*‖w‖^2) 0

theorem paired {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E →ₗᵢ[ℝ] F) (d o h : ℝ) (z w : E) :
    charge d o h z w - charge d o h (U z) (U w) = 0 := by
  have h : ‖U z + U w‖ = ‖z + w‖ := by rw [← U.map_add, U.norm_map]
  have h' := congrArg (fun r : ℝ => r^2) h
  simp only [norm_add_sq_real, U.norm_map] at h'
  have he : ⟪U z,U w⟫ = ⟪z,w⟫ := by linarith only [h']
  simp [charge, he]

/-- A finite test against every subset on the negative side and any one
subset on the positive side proves the claimed lower bound. -/
theorem hingeBound {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → ℝ) (q : κ → ℝ)
    (chosen : ι → Prop) [DecidablePred chosen] (m r : ℝ)
    (test : ∀ (use : κ → Prop) [DecidablePred use],
      r ≤ m + (∑ i, if chosen i then p i else 0) -
        (∑ j, if use j then q j else 0)) :
    r ≤ m + (∑ i, max (p i) 0) - (∑ j, max (q j) 0) := by
  classical
  have h := test (fun j => 0 ≤ q j)
  have hp : (∑ i, if chosen i then p i else 0) ≤ ∑ i, max (p i) 0 := by
    apply Finset.sum_le_sum
    intro i _
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hq : (∑ j, if 0 ≤ q j then q j else 0) = ∑ j, max (q j) 0 := by
    apply Finset.sum_congr rfl
    intro j _
    split
    next h' => exact (max_eq_left h').symm
    next h' => exact (max_eq_right (le_of_not_ge h')).symm
  rw [hq] at h
  linarith only [h,hp]

/-- Summation across all sites, assuming the external local bound and
the global pairing. The weight is the squared distance at each site. -/
theorem sumGap {ι : Type*} [Fintype ι] (D H weight : ι → ℝ)
    (localBound : ∀ i, weight i / 16 ≤ D i - 16 * H i)
    (cancel : ∑ i, D i = 0) :
    ∑ i, H i ≤ -(∑ i, weight i) / 256 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => localBound i
  rw [← Finset.sum_div, Finset.sum_sub_distrib, cancel, ← Finset.mul_sum] at h
  linarith only [h]

/-- The spectral loss absorbs the term linear in distance. -/
theorem stability (d eps n v w N s : ℝ) (hN : 0 < N) (hn : n^2 ≤ 4*N)
    (he : v ≤ -d^2/256 + 56*eps*d*n + 56*eps^2*n^2)
    (hw : 16*N*w - (4+s)*N ≤ v) :
    w ≤ (4+s)/16 + 50190*eps^2 := by
  have h := sq_nonneg (d-7168*eps*n)
  have hm := mul_le_mul_of_nonneg_left hn (sq_nonneg eps)
  apply le_of_mul_le_mul_left _ hN
  linarith only [he,hw,h,hm]

end
end Cloning.Blocks
