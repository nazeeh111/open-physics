import Vertices
import Drops

/-!
# Ordered lists of arbitrary length

Choose the positive differences before reducing the two lists. With
this choice fixed the test is linear in each list. The supporting-line
argument can therefore be applied twice.
-/

noncomputable section
open Finset
namespace Alignment

variable {k : ℕ} {f g : ℕ → ℝ} {S : ℝ}

def chosen (f g : ℕ → ℝ) (i : ℕ) : ℝ := if g i < f i then 1 else 0

theorem selected (k : ℕ) (f g : ℕ → ℝ) :
    D k f g = score k (chosen f g) f - score k (chosen f g) g := by
  unfold D score
  rw [← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  unfold chosen
  rcases lt_or_ge (g i) (f i) with a|a
  · rw [if_pos a,one_mul,one_mul,max_eq_right (sub_nonneg.mpr a.le)]
  · rw [if_neg (not_lt.mpr a),zero_mul,zero_mul,sub_zero,max_eq_left (sub_nonpos.mpr a)]

theorem selected_le (k : ℕ) (f g p q : ℕ → ℝ) :
    score k (chosen f g) p - score k (chosen f g) q ≤ D k p q := by
  unfold score D
  rw [← sum_sub_distrib]
  refine sum_le_sum ?_
  intro i _
  unfold chosen
  split
  · rw [one_mul,one_mul]
    exact le_max_right _ _
  · rw [zero_mul,zero_mul,sub_zero]
    exact le_max_left _ _

theorem score_neg (k : ℕ) (w f : ℕ → ℝ) :
    score k (fun i => -w i) f = -score k w f := by
  simp only [score,neg_mul,sum_neg_distrib]

theorem equal_totals (hk : 0 < k) (hf : Ordered k f) (hg : Ordered k g)
    (af : total k f = S) (ag : total k g = S) : D k f g ≤ E k S := by
  rw [selected]
  apply sub_le_iff_le_add.mpr
  apply canonical_support hk hf af
  intro p hp
  have u : score k (fun i => -chosen f g i) g ≤ E k S - score k (chosen f g) p := by
    refine canonical_support hk hg ag _ ?_
    intro q hq
    rw [score_neg]
    linarith only [(selected_le k f g p q).trans (canonical_bound hk hp hq)]
  rw [score_neg] at u
  linarith only [u]

theorem shrink {z : ℝ} (hz : 0 ≤ z) (h1 : z ≤ 1) (hf : Ordered k f) :
    Ordered k (fun i => z*f i) := by
  refine ⟨fun i hi => mul_nonneg hz (hf.1 i hi),?_⟩
  intro i j ij hj
  obtain ⟨a,b⟩ := hf.2 i j ij hj
  refine ⟨mul_le_mul_of_nonneg_left a hz,?_⟩
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left b hz).trans (by simpa using h1)

theorem smaller (hk : 0 < k) (hf : Ordered k f) (hg : Ordered k g)
    (h : total k f ≤ total k g) : D k f g ≤ E k (total k f) := by
  have s0 := total_nonneg hf
  by_cases a : total k g = 0
  · rw [D_eq]
    have u : 0 ≤ overlap k f g := sum_nonneg fun i hi =>
      le_min (hf.1 i (mem_range.mp hi)) (hg.1 i (mem_range.mp hi))
    exact (sub_nonpos.mpr ((h.trans a.le).trans u)).trans (E_nonneg k s0)
  have t := lt_of_le_of_ne (total_nonneg hg) (Ne.symm a)
  let z := total k f / total k g
  have b : z ≤ 1 := (div_le_one t).mpr h
  have c : 0 ≤ z := div_nonneg s0 t.le
  have e : total k (fun i => z*g i) = total k f := by
    unfold total
    rw [← mul_sum]
    exact div_mul_cancel₀ _ a
  refine le_trans ?_ (equal_totals hk hf (shrink c b hg) rfl e)
  exact D_second f fun i hi => mul_le_of_le_one_left (hg.1 i hi) b

/-- The sharp upper bound. The smaller total is taken before any rescaling. -/
theorem aligned (hk : 0 < k) (hf : Ordered k f) (hg : Ordered k g) :
    min (total k f) (total k g) - overlap k f g ≤ E k (min (total k f) (total k g)) := by
  rcases le_total (total k f) (total k g) with h|h
  · rw [min_eq_left h,← D_eq]
    exact smaller hk hf hg h
  · rw [min_eq_right h,overlap_swap,← D_eq]
    exact smaller hk hg hf h

theorem aligned_budget (hk : 0 < k) (hf : Ordered k f) (hg : Ordered k g)
    (h : min (total k f) (total k g) ≤ S) :
    min (total k f) (total k g) - overlap k f g ≤ E k S :=
  (aligned hk hf hg).trans (E_mono hk h)

end Alignment
