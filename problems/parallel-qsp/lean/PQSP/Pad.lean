import PQSP.Closure

/-! One extra root outside the interval permits a completely balanced split. -/
noncomputable section
namespace PQSP.Exchange
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pad (z : ι → ℂ) : Option ι → ℂ
  | none => 128
  | some i => z i

def dropPad (s : Finset (Option ι)) : Finset ι :=
  univ.filter fun i => some i ∈ s

lemma drop_compl (s : Finset (Option ι)) : dropPad sᶜ = (dropPad s)ᶜ := by
  ext i; simp [dropPad]

lemma drop_card (s : Finset (Option ι)) : (dropPad s).card ≤ s.card := by
  rw [← card_image_of_injective _ (Option.some_injective ι)]
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact (mem_filter.mp hi).2

lemma pad_value (z : ι → ℂ) (s : Finset (Option ι)) (x : ℝ) :
    values (pad z) s x =
      (if none ∈ s then ‖(x:ℂ)-128‖ else 1)*values z (dropPad s) x := by
  have e : values (pad z) s x =
      ∏ i : Option ι, (if i ∈ s then ‖(x:ℂ)-pad z i‖ else 1) := by
    rw [← prod_filter]
    simp [values]
  rw [e,Fintype.prod_option]
  simp only [values,dropPad,prod_filter,pad]

omit [Fintype ι] [DecidableEq ι] in
lemma pad_size (x : UnitSegment) :
    127 ≤ ‖((x:ℝ):ℂ)-128‖ ∧ ‖((x:ℝ):ℂ)-128‖ ≤ 129 := by
  have h : ‖((x:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_le.mpr x.property
  have he : ‖(128:ℂ)‖ = 128 := by norm_num
  have h1 := norm_sub_norm_le (128:ℂ) ((x:ℝ):ℂ)
  rw [norm_sub_rev] at h1
  constructor
  · linarith
  · linarith [norm_sub_le ((x:ℝ):ℂ) (128:ℂ)]

lemma drop_bound (z : ι → ℂ) (s : Finset (Option ι)) (m : ℕ)
    (h : Good (pad z) s (98*((m+m:ℕ):ℝ)^2)) :
    Good z (dropPad s) (400*(m:ℝ)^2) := by
  intro x y
  obtain ⟨t,ht⟩ := h x y
  have he : dropPad (univ : Finset (Option ι)) = univ := by ext; simp [dropPad]
  rw [pad_value,pad_value,pad_value,drop_compl,if_pos (mem_univ _),he] at ht
  refine ⟨t,?_⟩
  have h1 : 0 ≤ values z (dropPad s) x := prod_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ values z (dropPad s)ᶜ y := prod_nonneg fun _ _ => norm_nonneg _
  have h3 : 0 ≤ values z univ t := prod_nonneg fun _ _ => norm_nonneg _
  have hu : 98*((m+m:ℕ):ℝ)^2*(‖((t:ℝ):ℂ)-128‖*values z univ t) ≤
      127*(400*(m:ℝ)^2*values z univ t) := by
    have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pad_size t).2 h3)
      (sq_nonneg (m:ℝ))
    push_cast
    linarith [mul_nonneg (sq_nonneg (m:ℝ)) h3]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 127 by norm_num)
  refine le_trans ?_ (ht.trans hu)
  by_cases e : none ∈ s
  · rw [if_pos e,if_neg (by simpa using e : none ∉ sᶜ),one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pad_size x).1 (mul_nonneg h1 h2)
  · rw [if_neg e,if_pos (mem_compl.mpr e),one_mul]
    convert mul_le_mul_of_nonneg_right (pad_size y).1 (mul_nonneg h1 h2) using 1
    ring

end PQSP.Exchange
