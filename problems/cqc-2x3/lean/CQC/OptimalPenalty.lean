import CQC.MarginalPenalty

/-! The common shift which minimizes the penalty can always be chosen
from the scores themselves. The bound is attained over all tables with
fixed row and column masses. This is a classical statement, independent
of the attainability of those tables by any prescribed quantum state. -/
noncomputable section
namespace CQC.Cover.Transport
open CQC.Cover.Physical CQC.Entropy Finset
set_option maxHeartbeats 1600000

/-- A threshold that puts the target between the mass above the
threshold and the mass at or above it, including ties and zero masses. -/
theorem threshold {ι : Type*} [Fintype ι] [Nonempty ι] (u w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ ∑ i, w i) :
    ∃ k, (∑ i, if u k < u i then w i else 0) ≤ s ∧
      s ≤ ∑ i, if u k ≤ u i then w i else 0 := by
  classical
  let E := univ.filter fun k => s ≤ ∑ i, if u k ≤ u i then w i else 0
  have he : E.Nonempty := by
    obtain ⟨k,_,hk⟩ := exists_min_image univ u univ_nonempty
    refine ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    refine le_trans ht (le_of_eq (sum_congr rfl fun i hi => ?_))
    rw [if_pos (hk i hi)]
  obtain ⟨k,hk,hm⟩ := exists_max_image E u he
  refine ⟨k,?_,(mem_filter.mp hk).2⟩
  let F := univ.filter fun i => u k < u i
  by_cases hf : F.Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image F u hf
    have hlt : u k < u j := (mem_filter.mp hj).2
    have hj' : (∑ i, if u j ≤ u i then w i else 0) < s := by
      by_contra! h
      exact (not_le_of_gt hlt) (hm j (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine le_trans (sum_le_sum fun i hi => ?_) hj'.le
    by_cases h : u k < u i
    · rw [if_pos h,if_pos (hmin i (mem_filter.mpr ⟨hi,h⟩))]
    rw [if_neg h]
    split
    · exact hw i
    exact le_rfl
  refine le_trans (le_of_eq (sum_eq_zero fun i hi => ?_)) hs
  exact if_neg fun h => hf ⟨i,mem_filter.mpr ⟨hi,h⟩⟩

/-- Interpolate linearly between the two ways to allocate ties. -/
theorem interpolate {l r s : ℝ} (hl : l ≤ s) (hr : s ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ l + t * (r - l) = s := by
  rcases (hl.trans hr).eq_or_lt with h|h
  · exact ⟨0,le_rfl,zero_le_one,by rw [zero_mul,add_zero]; exact le_antisymm hl (hr.trans h.ge)⟩
  have hpos := sub_pos.mpr h
  refine ⟨(s-l)/(r-l),div_nonneg (sub_nonneg.mpr hl) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right hr l),?_⟩
  rw [div_mul_cancel₀ _ hpos.ne']
  ring

theorem optimal {q : Boundary.Table} (hq : ∀ i j, 0 ≤ q i j) (u : B → ℝ) :
    ∃ (k : B) (p : Boundary.Table), (∀ i j, 0 ≤ p i j) ∧
      firstMarg p = firstMarg q ∧ secondMarg p = secondMarg q ∧
      (∑ j, (p 0 j - q 0 j) * u j) = penalty q u (u k) ∧
      ∀ c : ℝ, penalty q u (u k) ≤ penalty q u c := by
  let w := fun j => q 0 j + q 1 j
  have hw : ∀ j, 0 ≤ w j := fun j => add_nonneg (hq 0 j) (hq 1 j)
  obtain ⟨k,hl,hr⟩ := threshold u w hw (∑ j, q 0 j)
    (sum_nonneg fun j _ => hq 0 j)
    (sum_le_sum fun j _ => le_add_of_nonneg_right (hq 1 j))
  obtain ⟨t,ht,ht',htm⟩ := interpolate hl hr
  let f (j : B) := (if u k < u j then w j else 0) +
    t * ((if u k ≤ u j then w j else 0) - (if u k < u j then w j else 0))
  have total : ∑ j, f j = ∑ j, q 0 j := by
    simp only [f,sum_add_distrib,← mul_sum,sum_sub_distrib]
    exact htm
  have fs (j : B) : 0 ≤ f j ∧ f j ≤ w j := by
    rcases lt_trichotomy (u k) (u j) with h|h|h
    · simp [f,h,h.le,hw]
    · rw [show f j = t * w j by simp [f,h]]
      exact ⟨mul_nonneg ht (hw j),mul_le_of_le_one_left (hw j) ht'⟩
    simp [f,not_le_of_gt h,not_lt_of_ge h.le,hw]
  let p : Boundary.Table := fun i j => if i = 0 then f j else w j - f j
  have hp : ∀ i j, 0 ≤ p i j := by
    intro i j
    dsimp [p]
    split
    · exact (fs j).1
    exact sub_nonneg.mpr (fs j).2
  have ha : firstMarg p = firstMarg q := by
    funext i
    fin_cases i
    · exact total
    change (∑ j, (w j - f j)) = ∑ j, q 1 j
    rw [sum_sub_distrib,total]
    simp only [w,sum_add_distrib]
    ring
  have hb : secondMarg p = secondMarg q := by
    funext j
    rw [secondMarg,secondMarg,Fin.sum_univ_two,Fin.sum_univ_two]
    change f j + (w j - f j) = w j
    ring
  have value : (∑ j, (p 0 j - q 0 j) * u j) = penalty q u (u k) := by
    have mass : ∑ j, (f j - q 0 j) = 0 := by rw [sum_sub_distrib,total,sub_self]
    change (∑ j, (f j - q 0 j) * u j) = _
    calc
      _ = ∑ j, (f j - q 0 j) * (u j - u k) := by
        simp only [mul_sub,sum_sub_distrib,← sum_mul,mass,zero_mul,sub_zero]
      _ = _ := by
        apply sum_congr rfl
        intro j _
        have b : -q 0 j ≤ q 1 j := (neg_nonpos.mpr (hq 0 j)).trans (hq 1 j)
        rcases lt_trichotomy (u k) (u j) with h|h|h
        · rw [max_eq_right (mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h.le))]
          rw [show f j = q 0 j + q 1 j by simp [f,h,h.le,w]]
          ring
        · rw [h,sub_self,mul_zero,mul_zero,mul_zero,max_self]
        rw [max_eq_left (mul_le_mul_of_nonpos_right b (sub_nonpos.mpr h.le))]
        rw [show f j = 0 by simp [f,not_le_of_gt h,not_lt_of_ge h.le],zero_sub]
  exact ⟨k,p,hp,ha,hb,value,fun c => value.ge.trans (coupling hp ha hb u c)⟩

#print axioms threshold
#print axioms interpolate
#print axioms optimal

end CQC.Cover.Transport
