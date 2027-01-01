import Saari.FourGram
import Mathlib.Tactic.LinearCombination

/-!
# Double centering the instantaneous tests

Passing from the differentiated pair squares to the centered Gram
matrices needs only a weighted double sum, including at flat states.
-/

noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Saari.Mechanics

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : ι → ℝ} {c : ι → ι → ℝ} {x v : ι → E}

theorem spring_total (m : ι → ℝ) (hc : ∀ i j, c i j = c j i) (x : ι → E) :
    (∑ i, m i • spring m c x i) = 0 := by
  let y (i j : ι) := m i • (c i j * m j) • (x j - x i)
  have h (i j : ι) : - y i j = y j i := by
    unfold y
    rw [smul_smul, smul_smul, hc i j, ← neg_sub (x i) (x j), smul_neg, neg_neg]
    congr 1
    ring
  have he : (∑ i, ∑ j, y i j) = -(∑ i, ∑ j, y i j) := by
    simp only [← sum_neg_distrib, h]
    exact sum_comm
  simp only [spring, Finset.smul_sum]
  have ht : (2:ℝ) • (∑ i, ∑ j, y i j) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr he
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

theorem zero_centered_form [Nonempty ι] (hm : ∀ i, 0 < m i) (B : ι → ι → ℝ)
    (hr : ∀ i, (∑ j, m j * B i j) = 0)
    (hd : ∀ i j, B i i + B j j - 2 * B i j = 0) (i j : ι) : B i j = 0 := by
  have hM : 0 < ∑ k, m k := sum_pos (fun k _ => hm k) univ_nonempty
  have he (k : ι) : (∑ l, m l) * B k k + (∑ l, m l * B l l) = 0 := by
    have h : (∑ l, (m l * B k k + m l * B l l - 2 * (m l * B k l))) = 0 := by
      refine sum_eq_zero fun l _ => ?_
      linear_combination m l * hd k l
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hr, mul_zero, sub_zero,
      ← sum_mul] at h
    exact h
  have heq (k : ι) : B k k = B i i :=
    mul_left_cancel₀ hM.ne' (by linarith only [he k,he i])
  have hz := he i
  have hk : (∑ l, m l * B l l) = (∑ l, m l) * B i i := by
    rw [sum_mul]
    exact sum_congr rfl fun l _ => congrArg (fun y => m l * y) (heq l)
  rw [hk] at hz
  have hi := (mul_eq_zero.mp (show (∑ k, m k) * B i i = 0 by
    linarith only [hz])).resolve_left hM.ne'
  linarith only [hd i j,heq j,hi]

/-- All four equations concern the squared distance of a single pair.
The factors 2 common to each equation have been divided out. -/
structure FourEdges (x v a b d : ι → E) : Prop where
  one (i j : ι) : ⟪x i-x j,v i-v j⟫ = 0
  two (i j : ι) : ⟪x i-x j,a i-a j⟫ + ⟪v i-v j,v i-v j⟫ = 0
  three (i j : ι) : ⟪x i-x j,b i-b j⟫ + 3 * ⟪v i-v j,a i-a j⟫ = 0
  four (i j : ι) : ⟪x i-x j,d i-d j⟫ + 4 * ⟪v i-v j,b i-b j⟫ +
    3 * ⟪a i-a j,a i-a j⟫ = 0

theorem FourEdges.toGram [Nonempty ι] (hm : ∀ i, 0 < m i) (hc : ∀ i j, c i j = c j i)
    (hx : (∑ i, m i • x i) = 0) (hv : (∑ i, m i • v i) = 0)
    (h : FourEdges x v (spring m c x) (spring m c v) (spring m c (spring m c x))) :
    FourGram m c x v := by
  let a := spring m c x
  let b := spring m c v
  let d := spring m c a
  have ha : (∑ i, m i • a i) = 0 := spring_total m hc x
  have hb : (∑ i, m i • b i) = 0 := spring_total m hc v
  have hd : (∑ i, m i • d i) = 0 := spring_total m hc a
  have hh : FourEdges x v a b d := h
  constructor
  · refine zero_centered_form hm (fun i j => ⟪x i,v j⟫ + ⟪v i,x j⟫) ?_ ?_
    · intro i
      dsimp only
      simp only [mul_add, mul_left_comm (m _) (2 : ℝ), mul_left_comm (m _) (3 : ℝ),
        mul_left_comm (m _) (4 : ℝ), mul_left_comm (m _) (6 : ℝ), sum_add_distrib,
        ← mul_sum]
      simp only [← real_inner_smul_right, ← inner_sum, hx,hv,ha,hb,hd,inner_zero_right,
        mul_zero, add_zero, zero_add]
    · intro i j
      have hz := hh.one i j
      simp only [inner_sub_left,inner_sub_right,real_inner_comm] at hz ⊢
      linarith only [hz]
  · refine zero_centered_form hm (fun i j => ⟪x i,a j⟫ + ⟪a i,x j⟫ + 2 * ⟪v i,v j⟫) ?_ ?_
    · intro i
      dsimp only
      simp only [mul_add, mul_left_comm (m _) (2 : ℝ), mul_left_comm (m _) (3 : ℝ),
        mul_left_comm (m _) (4 : ℝ), mul_left_comm (m _) (6 : ℝ), sum_add_distrib,
        ← mul_sum]
      simp only [← real_inner_smul_right, ← inner_sum, hx,hv,ha,hb,hd,inner_zero_right,
        mul_zero, add_zero, zero_add]
    · intro i j
      have hz := hh.two i j
      simp only [inner_sub_left,inner_sub_right,real_inner_comm] at hz ⊢
      linarith only [hz]
  · refine zero_centered_form hm (fun i j => ⟪x i,b j⟫ + ⟪b i,x j⟫ + 3 * ⟪v i,a j⟫ + 3 * ⟪a i,v j⟫) ?_ ?_
    · intro i
      dsimp only
      simp only [mul_add, mul_left_comm (m _) (2 : ℝ), mul_left_comm (m _) (3 : ℝ),
        mul_left_comm (m _) (4 : ℝ), mul_left_comm (m _) (6 : ℝ), sum_add_distrib,
        ← mul_sum]
      simp only [← real_inner_smul_right, ← inner_sum, hx,hv,ha,hb,hd,inner_zero_right,
        mul_zero, add_zero, zero_add]
    · intro i j
      have hz := hh.three i j
      simp only [inner_sub_left,inner_sub_right,real_inner_comm] at hz ⊢
      linarith only [hz]
  · refine zero_centered_form hm (fun i j => ⟪x i,d j⟫ + ⟪d i,x j⟫ + 4 * ⟪v i,b j⟫ + 4 * ⟪b i,v j⟫ + 6 * ⟪a i,a j⟫) ?_ ?_
    · intro i
      dsimp only
      simp only [mul_add, mul_left_comm (m _) (2 : ℝ), mul_left_comm (m _) (3 : ℝ),
        mul_left_comm (m _) (4 : ℝ), mul_left_comm (m _) (6 : ℝ), sum_add_distrib,
        ← mul_sum]
      simp only [← real_inner_smul_right, ← inner_sum, hx,hv,ha,hb,hd,inner_zero_right,
        mul_zero, add_zero, zero_add]
    · intro i j
      have hz := hh.four i j
      simp only [inner_sub_left,inner_sub_right,real_inner_comm] at hz ⊢
      linarith only [hz]

end Saari.Mechanics
