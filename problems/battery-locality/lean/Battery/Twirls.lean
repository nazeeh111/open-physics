import Battery.Qubit
import Battery.WitnessNorm

/-! # Contractive restrictions, constructed on the actual joint matrices

At a site to be discarded, averaging conjugation by Z deletes the off-diagonal
blocks. Averaging by X then replaces both remaining blocks by their mean.
The auxiliary register is left untouched. The maps are applied to the whole
charger before taking the operator norm.
-/

noncomputable section

namespace Battery.Qubit

open Finset Matrix
open scoped Matrix.L2OpNorm

section Mean

variable {α : Type} [Fintype α] [DecidableEq α]
local notation "Mat" => Matrix α α ℂ

def mean (P A : Mat) := (2 : ℂ)⁻¹ • (A + P * A * P)

omit [DecidableEq α] in
theorem mean_sa {P A : Mat} (hp : star P = P) (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (mean P A) := by
  simp only [mean, isSelfAdjoint_iff, star_smul, star_inv₀, star_ofNat, star_add,
    Matrix.star_mul, hp, ha.star_eq, mul_assoc]

theorem mean_norm {P : Mat} (hp : ‖P‖ = 1) (A : Mat) : ‖mean P A‖ ≤ ‖A‖ := by
  have he : ‖P * A * P‖ ≤ ‖A‖ := by
    calc
      _ ≤ ‖P * A‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖P * A‖ := by rw [hp, mul_one]
      _ ≤ ‖P‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖A‖ := by rw [hp, one_mul]
  rw [mean, norm_smul, norm_inv, Complex.norm_ofNat]
  linarith [norm_add_le A (P * A * P)]

omit [DecidableEq α] in
theorem mean_sum {β : Type} [Fintype β] (P : Mat) (A : β → Mat) :
    mean P (∑ b, A b) = ∑ b, mean P (A b) := by
  simp only [mean, mul_sum, sum_mul, sum_add_distrib, smul_sum, smul_add]

theorem right_signed (f : α → α) (w : α → ℂ) (hf : Function.Involutive f)
    (A : Mat) (x y : α) : (A * Witness.signed f w) x y = A x (f y) * w (f y) := by
  rw [Matrix.mul_apply, sum_eq_single_of_mem (f y) (mem_univ _)]
  · rw [Witness.signed_apply, hf y, if_pos rfl]
  · intro z _ hz
    have he : y ≠ f z := by
      intro h
      apply hz
      rw [h, hf z]
    rw [Witness.signed_apply, if_neg he, mul_zero]

end Mean

variable {ι D β : Type} [DecidableEq ι] [Fintype ι] [DecidableEq D] [Fintype D]

def bitX (i : ι) : Op ι D := Witness.signed (flip i) (fun _ => 1)
def bitZ (i : ι) : Op ι D := Witness.signed id (fun x => Witness.zBit (x.1 i))

omit [Fintype D] in
theorem bitX_star (i : ι) : star (bitX i (D := D)) = bitX i :=
  Witness.signed_star _ _ (flip_twice i) (fun _ => rfl) (fun _ => star_one _)

omit [DecidableEq ι] [Fintype D] in
theorem bitZ_star (i : ι) : star (bitZ i (D := D)) = bitZ i :=
  Witness.signed_star _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => Witness.zBit_star _)

theorem bitX_sq (i : ι) : bitX i * bitX i = (1 : Op ι D) :=
  Witness.signed_square _ _ (flip_twice i) (fun _ => rfl) (fun _ => one_mul _)

theorem bitZ_sq (i : ι) : bitZ i * bitZ i = (1 : Op ι D) :=
  Witness.signed_square _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => Witness.zBit_sq _)

def twirl (i : ι) (A : Op ι D) := mean (bitX i) (mean (bitZ i) A)

theorem twirl_sa (i : ι) {A : Op ι D} (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (twirl i A) :=
  mean_sa (bitX_star i) (mean_sa (bitZ_star i) ha)

theorem twirl_norm [Nonempty D] (i : ι) (A : Op ι D) : ‖twirl i A‖ ≤ ‖A‖ :=
  (mean_norm (Witness.norm_involution _ (bitX_star i) (bitX_sq i)) _).trans
    (mean_norm (Witness.norm_involution _ (bitZ_star i) (bitZ_sq i)) _)

theorem twirl_sum [Fintype β] (i : ι) (A : β → Op ι D) :
    twirl i (∑ b, A b) = ∑ b, twirl i (A b) := by
  unfold twirl
  rw [mean_sum, mean_sum]

theorem dephase (i : ι) (A : Op ι D) (x y : Basis ι D) :
    mean (bitZ i) A x y = if x.1 i = y.1 i then A x y else 0 := by
  rw [mean, Matrix.smul_apply, Matrix.add_apply, bitZ, right_signed _ _ (fun _ => rfl),
    Witness.signed_mul, smul_eq_mul]
  cases hx : x.1 i <;> cases hy : y.1 i <;> simp [Witness.zBit, hx, hy] <;> ring

theorem twirl_entry (i : ι) (A : Op ι D) (x y : Basis ι D) :
    twirl i A x y = if x.1 i = y.1 i then
      (2 : ℂ)⁻¹ * (A x y + A (flip i x) (flip i y)) else 0 := by
  rw [twirl, mean, Matrix.smul_apply, Matrix.add_apply, bitX, right_signed _ _ (flip_twice i),
    Witness.signed_mul, smul_eq_mul, mul_one, one_mul, dephase, dephase]
  by_cases h : x.1 i = y.1 i <;> simp [h]

theorem twirl_inactive (i : ι) (A : Op ι D) : Inactive i (twirl i A) := by
  constructor
  · intro x y h
    rw [twirl_entry, if_neg h]
  · intro x y
    rw [twirl_entry, twirl_entry, flip_twice i x, flip_twice i y, add_comm]
    simp

theorem Inactive.fixed {i : ι} {A : Op ι D} (h : Inactive i A) : twirl i A = A := by
  ext x y
  rw [twirl_entry, h.2]
  by_cases he : x.1 i = y.1 i
  · rw [if_pos he]
    ring
  · rw [if_neg he, h.1 x y he]

theorem Inactive.preserve {i : ι} {A : Op ι D} (h : Inactive i A) (j : ι) :
    Inactive i (twirl j A) := by
  by_cases hn : i = j
  · subst j
    exact twirl_inactive i A
  constructor
  · intro x y he
    rw [twirl_entry, h.1 x y he, h.1 _ _ (by simpa [hn] using he)]
    simp
  · intro x y
    rw [twirl_entry, twirl_entry, h.2, flip_pair j i x, flip_pair j i y, h.2]
    simp [Ne.symm hn]

/-- Apply the discarded-site twirls, in a fixed order independent of the term. -/
def applyList (S : Finset ι) : List ι → Op ι D → Op ι D
  | [], A => A
  | i :: t, A => if i ∈ S then applyList S t A else twirl i (applyList S t A)

theorem keep_inactive (S : Finset ι) (l : List ι) {i : ι} {A : Op ι D} (ha : Inactive i A) :
    Inactive i (applyList S l A) := by
  induction l with
  | nil => exact ha
  | cons j t ih =>
    rw [applyList]
    split
    · exact ih
    · exact ih.preserve j

theorem make_inactive (S : Finset ι) (l : List ι) (A : Op ι D) {i : ι}
    (hi : i ∉ S) (hl : i ∈ l) : Inactive i (applyList S l A) := by
  induction l with
  | nil => cases hl
  | cons j t ih =>
    rcases List.mem_cons.mp hl with rfl | ht
    · rw [applyList, if_neg hi]
      exact twirl_inactive _ _
    · rw [applyList]
      split
      · exact ih ht
      · exact (ih ht).preserve j

theorem list_inter {Y : Finset ι} {A : Op ι D} (h : Supported Y A)
    (S : Finset ι) (l : List ι) : applyList (Y ∩ S) l A = applyList S l A := by
  induction l with
  | nil => rfl
  | cons j t ih =>
    rw [applyList, applyList, ih]
    by_cases hy : j ∈ Y
    · simp [hy]
    · simp [hy, (keep_inactive S t (h j hy)).fixed]

def restrictTo (S : Finset ι) (A : Op ι D) : Op ι D := applyList S univ.toList A

theorem restrict_supported (S : Finset ι) (A : Op ι D) : Supported S (restrictTo S A) :=
  fun _ hi => make_inactive _ _ _ hi (mem_toList.mpr (mem_univ _))

theorem restrict_inter {Y : Finset ι} {A : Op ι D} (h : Supported Y A) (S : Finset ι) :
    restrictTo (Y ∩ S) A = restrictTo S A := list_inter h _ _

theorem restrict_fixed {Y : Finset ι} {A : Op ι D} (h : Supported Y A) :
    restrictTo Y A = A := by
  have he : ∀ l, applyList univ l A = A := by
    intro l
    induction l with
    | nil => rfl
    | cons j t ih => simp [applyList, ih]
  simpa only [inter_univ, restrictTo, he] using restrict_inter h univ

theorem restrict_sa (S : Finset ι) {A : Op ι D} (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (restrictTo S A) := by
  unfold restrictTo
  induction (univ : Finset ι).toList with
  | nil => exact ha
  | cons j t ih => rw [applyList]; split; exact ih; exact twirl_sa j ih

theorem restrict_total [Nonempty D] [Fintype β] (S : Finset ι) (A : β → Op ι D) :
    ‖∑ b, restrictTo S (A b)‖ ≤ ‖∑ b, A b‖ := by
  unfold restrictTo
  induction (univ : Finset ι).toList with
  | nil => exact le_rfl
  | cons j t ih =>
    by_cases hj : j ∈ S
    · simpa only [applyList, if_pos hj] using ih
    · simp only [applyList, if_neg hj, ← twirl_sum]
      exact (twirl_norm j _).trans ih

end Battery.Qubit
