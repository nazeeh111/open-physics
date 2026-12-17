import CQC.Holevo

/-! The squared contrast contraction for a binary symmetric channel.
The proof applies to columns of arbitrary masses including zero. -/

noncomputable section
namespace CQC.Entropy
open Finset Set

abbrev Pair := Fin 2 → ℝ

def bsc (a : ℝ) (x : Pair) (i : Fin 2) : ℝ :=
  a*x i + (1-a)*x (1-i)

theorem bsc_nonneg {x : Pair} {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hx : ∀ i, 0 ≤ x i) (i : Fin 2) : 0 ≤ bsc a x i :=
  add_nonneg (mul_nonneg ha.1 (hx _)) (mul_nonneg (sub_nonneg.mpr ha.2) (hx _))

theorem bsc_sum (a : ℝ) (x : Pair) : ∑ i, bsc a x i = ∑ i, x i := by
  simp only [Fin.sum_univ_two, bsc, sub_self, sub_zero]
  ring

private theorem bsc_support {x y : Pair} {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, x i ≠ 0 → 0 < y i)
    (i : Fin 2) (h : bsc a x i ≠ 0) : 0 < bsc a y i := by
  apply lt_of_le_of_ne (bsc_nonneg ha hy i)
  intro h0
  have hu : a*y i = 0 := by
    have hv := mul_nonneg (sub_nonneg.mpr ha.2) (hy (1-i))
    unfold bsc at h0
    linarith only [h0,hv,mul_nonneg ha.1 (hy i)]
  have hv : (1-a)*y (1-i) = 0 := by
    unfold bsc at h0
    linarith
  have ht : ∀ b j, b*y j = 0 → b*x j = 0 := by
    intro b j h'
    rcases mul_eq_zero.mp h' with h'|h'
    · simp [h']
    by_cases hx : x j = 0
    · simp [hx]
    exact ((hs j hx).ne' h').elim
  exact h (by rw [bsc,ht _ _ hu,ht _ _ hv,add_zero])

def mid (t x y : ℝ) : ℝ := (1-t)*x+t*y

private theorem one_term {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    x / mix t (y/x) = 2*x-mid t x y + (x-mid t x y)^2/(mid t x y) := by
  have h1 := ht.1
  rcases hx.eq_or_lt with h|h
  · subst x
    by_cases h0 : y = 0
    · simp [h0, mid]
    simp only [zero_div, mid, mul_zero, zero_add, zero_sub]
    field_simp
    ring
  have hz : 0 < mid t x y :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) h) (mul_nonneg h1.le hy)
  have hh : mix t (y/x) = mid t x y / x := by unfold mix mid; field_simp
  rw [hh]
  field_simp
  ring

def midPair (t : ℝ) (x y : Pair) : Pair := fun i => mid t (x i) (y i)

private theorem two_terms {x y : Pair} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hm : ∑ i, x i = ∑ i, y i) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let d := midPair t x y
    curve x (fun i => y i/x i) t - ∑ i, x i =
    (x 0-d 0)^2*(1/d 0+1/d 1) := by
  dsimp only
  simp only [curve, Fin.sum_univ_two] at hm ⊢
  rw [one_term (hx 0) (hy 0) ht,one_term (hx 1) (hy 1) ht]
  have eq : mid t (x 0) (y 0)+mid t (x 1) (y 1) = x 0+x 1 := by
    unfold mid
    linarith only [congrArg (fun a => t*a) hm]
  have h : (x 1 - mid t (x 1) (y 1))^2 = (x 0 - mid t (x 0) (y 0))^2 := by
    rw [show x 1 - mid t (x 1) (y 1) = -(x 0 - mid t (x 0) (y 0)) by linarith, neg_sq]
  simp only [midPair]
  rw [h]
  convert congrArg (fun z => 2*(x 0+x 1)-z-(x 0+x 1)+
    (x 0-mid t (x 0) (y 0))^2*(1/mid t (x 0) (y 0)+1/mid t (x 1) (y 1))) eq using 1 <;> ring

private theorem reciprocal_bsc {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    {x : Pair} (hx : ∀ i, 0 < x i) :
    1/bsc a x 0+1/bsc a x 1 ≤ 1/x 0 + 1/x 1 := by
  have hp : ∀ i, 0 < bsc a x i := by
    intro i
    rcases ha.1.eq_or_lt with h|h
    · simpa [bsc,← h] using hx (1-i)
    exact add_pos_of_pos_of_nonneg (mul_pos h (hx i))
      (mul_nonneg (sub_nonneg.mpr ha.2) (hx _).le)
  have hd : x 0*x 1 ≤ bsc a x 0 * bsc a x 1 := by
    simp only [bsc,sub_self,sub_zero]
    linarith only [mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2))
      (sq_nonneg (x 0 - x 1))]
  have hs := bsc_sum a x
  simp only [Fin.sum_univ_two] at hs
  rw [div_add_div _ _ (hp 0).ne' (hp 1).ne',div_add_div _ _ (hx 0).ne' (hx 1).ne']
  simp only [one_mul, mul_one, add_comm (bsc a x 1), add_comm (x 1), hs]
  exact div_le_div_of_nonneg_left (add_pos (hx 0) (hx 1)).le (mul_pos (hx 0) (hx 1)) hd


private theorem binary_compare {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    {x y : Pair} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hm : ∑ i, x i = ∑ i, y i) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    curve (bsc a x) (fun i => bsc a y i / bsc a x i) t - ∑ i, bsc a x i ≤
      (2*a-1)^2 * (curve x (fun i => y i / x i) t - ∑ i, x i) := by
  have hs : ∑ i, bsc a x i = ∑ i, bsc a y i := by rw [bsc_sum,bsc_sum,hm]
  rw [two_terms (bsc_nonneg ha hx) (bsc_nonneg ha hy) hs ht,two_terms hx hy hm ht]
  have hd : midPair t (bsc a x) (bsc a y) = bsc a (midPair t x y) := by
    funext i
    simp only [midPair,mid,bsc]
    ring
  let d := midPair t x y
  have he : bsc a x 0 - bsc a d 0 = (2*a-1)*(x 0 - d 0) := by
    have h : x 0+x 1 = d 0+d 1 := by
      simp only [Fin.sum_univ_two] at hm
      simp only [d,midPair,mid]
      linarith only [congrArg (fun z => t*z) hm]
    simp only [bsc,sub_zero]
    linarith only [h,congrArg (fun z => a*z) h]
  rw [hd,he,mul_pow,mul_assoc]
  by_cases hxy : x 0 = d 0
  · unfold d at hxy ⊢
    simp only [hxy, sub_self, sq, zero_mul,mul_zero,le_refl]
  have h1 : x 1 ≠ d 1 := by
    simp only [Fin.sum_univ_two] at hm
    intro h
    apply hxy
    simp only [d, midPair, mid] at h ⊢
    linarith only [h,congrArg (fun z => t*z) hm]
  have hpos : ∀ i, 0 < d i := by
    intro i
    have hxi : x i ≠ d i := by
      have hf : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases hf i with rfl|rfl
      · exact hxy
      · exact h1
    have h0 : 0 ≤ d i := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (hx i))
      (mul_nonneg ht.1.le (hy i))
    apply lt_of_le_of_ne h0
    intro h
    apply hxi
    have hh : (1-t)*x i = 0 := by
      unfold d midPair mid at h
      linarith only [h,mul_nonneg ht.1.le (hy i),
        mul_nonneg (sub_nonneg.mpr ht.2.le) (hx i)]
    exact ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ht.2.ne')).trans h
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (reciprocal_bsc ha hpos) (sq_nonneg _)) (sq_nonneg _)

variable {I : Type*} [Fintype I]

private theorem logratio {x y : I → ℝ} (hs : ∀ i, x i ≠ 0 → 0 < y i) :
    classicalD x y = ∑ i, -x i * Real.log (y i / x i) := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x i = 0
  · simp [h]
  rw [Real.log_div (hs i h).ne' h]
  ring

/-- Binary strong data processing on a column, with no strict
positivity assumption. -/
theorem bsc_dpi {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) {x y : Pair}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hm : ∑ i, x i = ∑ i, y i)
    (hs : ∀ i, x i ≠ 0 → 0 < y i) :
    classicalD (bsc a x) (bsc a y) ≤ (2*a-1)^2 * classicalD x y := by
  have hs' := bsc_support ha hy hs
  rw [logratio hs', logratio hs]
  refine scaled_log_comparison (p := bsc a x) (q := x)
    (r := fun i => bsc a y i / bsc a x i) (u := fun i => y i / x i)
    (fun i => div_nonneg (bsc_nonneg ha hy i) (bsc_nonneg ha hx i))
    (fun i => div_nonneg (hy i) (hx i)) ?_ ?_ (fun _ ht => binary_compare ha hx hy hm ht)
  · exact fun i h => div_pos (hs' i h)
      (lt_of_le_of_ne (bsc_nonneg ha hx i) (Ne.symm h))
  · exact fun i h => div_pos (hs i h) (lt_of_le_of_ne (hx i) (Ne.symm h))

def pass (a : ℝ) (p : Fin 2 → I → ℝ) (j : Fin 2) (i : I) : ℝ :=
  bsc a (fun k => p k i) j

def colLaw (p : Fin 2 → I → ℝ) (i : I) : Pair :=
  fun j => secondMarg p i * firstMarg p j

theorem info_cols {p : Fin 2 → I → ℝ} (hp : ∀ j i, 0 ≤ p j i) :
    information p = ∑ i, classicalD (fun j => p j i) (colLaw p i) := by
  have ht : ∀ i j, p j i * Real.log (colLaw p i j) =
      p j i * Real.log (secondMarg p i) + p j i * Real.log (firstMarg p j) := by
    intro i j
    by_cases h : p j i = 0
    · simp [h]
    have h1 := lt_of_le_of_ne (hp j i) (Ne.symm h)
    have s : 0 < secondMarg p i := lt_of_lt_of_le h1
      (single_le_sum (f := fun k => p k i) (fun k _ => hp k i) (mem_univ j))
    have r : 0 < firstMarg p j := lt_of_lt_of_le h1
      (single_le_sum (f := fun k => p j k) (fun k _ => hp j k) (mem_univ i))
    rw [colLaw, Real.log_mul s.ne' r.ne',mul_add]
  unfold information entropy classicalD
  simp only [mul_sub, ht, sum_add_distrib, sum_sub_distrib,sum_neg_distrib]
  rw [sum_comm (s := (univ : Finset I)) (f := fun i j => p j i * Real.log (p j i)),
      sum_comm (s := (univ : Finset I)) (f := fun i j => p j i * Real.log (firstMarg p j))]
  simp only [← sum_mul]
  change _ = _ - ((∑ i, secondMarg p i * Real.log (secondMarg p i)) +
    ∑ j, firstMarg p j * Real.log (firstMarg p j))
  ring

theorem bsc_information {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    {p : Fin 2 → I → ℝ} (hp : ∀ j i, 0 ≤ p j i) (hm : ∑ j, ∑ i, p j i = 1) :
    mutualBits (pass a p) ≤ (2*a-1)^2 * mutualBits p := by
  have hp' : ∀ j i, 0 ≤ pass a p j i := fun j i => bsc_nonneg ha (fun k => hp k i) j
  have hcol (i : I) : colLaw (pass a p) i = bsc a (colLaw p i) := by
    have hs : secondMarg (pass a p) i = secondMarg p i :=
      bsc_sum a (fun j => p j i)
    funext j
    unfold colLaw
    rw [hs]
    simp only [firstMarg,pass,bsc,sum_add_distrib, ← mul_sum]
    ring
  unfold mutualBits
  rw [info_cols hp',info_cols hp,← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  refine sum_le_sum fun i _ => ?_
  rw [hcol]
  apply bsc_dpi ha (fun j => hp j i)
  · exact fun j => mul_nonneg (sum_nonneg fun k _ => hp k i) (sum_nonneg fun k _ => hp j k)
  · simp only [colLaw, ← mul_sum, firstMarg, hm, mul_one]
    rfl
  · intro j h
    have h1 := lt_of_le_of_ne (hp j i) (Ne.symm h)
    exact mul_pos (lt_of_lt_of_le h1
      (single_le_sum (f := fun k => p k i) (fun k _ => hp k i) (mem_univ j)))
      (lt_of_lt_of_le h1
      (single_le_sum (f := fun k => p j k) (fun k _ => hp j k) (mem_univ i)))

theorem info_nonneg {p : Fin 2 → I → ℝ} (hp : ∀ j i, 0 ≤ p j i)
    (hm : ∑ j, ∑ i, p j i = 1) : 0 ≤ mutualBits p := by
  unfold mutualBits
  rw [info_cols hp]
  apply div_nonneg _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  refine sum_nonneg fun i _ => classical_nonneg (fun j => hp j i)
    (fun j => mul_nonneg (sum_nonneg fun k _ => hp k i) (sum_nonneg fun k _ => hp j k)) ?_ ?_
  · intro j h
    have h1 := lt_of_le_of_ne (hp j i) (Ne.symm h)
    exact mul_pos (lt_of_lt_of_le h1
      (single_le_sum (f := fun k => p k i) (fun k _ => hp k i) (mem_univ j)))
      (lt_of_lt_of_le h1
      (single_le_sum (f := fun k => p j k) (fun k _ => hp j k) (mem_univ i)))
  · simp only [colLaw, ← mul_sum, firstMarg, hm, mul_one]
    rfl

end CQC.Entropy
