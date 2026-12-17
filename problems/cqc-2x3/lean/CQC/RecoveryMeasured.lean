import CQC.Recovery
import CQC.RecoveryConstant

/-! The Hilbert--Schmidt remainder for rank-one projective measurements.
No lower bound on a nonzero eigenvalue or an occupied outcome is assumed. -/

noncomputable section
namespace CQC.Entropy.Recovery

open Finset
open scoped InnerProductSpace ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

def root (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (l : A → ℝ) (i j : I) : ℂ :=
  entry U (fun a => Real.sqrt (l a)) (Q i) (Q j)

theorem root_mask (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (l : A → ℝ) (i j : I) :
    ⟪Q i,mask U (fun a => Real.sqrt (l a)) (Q j)⟫_ℂ = root Q U l i j := by
  simp only [mask, root, entry, inner_sum, inner_smul_right]
  exact sum_congr rfl fun a _ => by ring

theorem root_conj (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (l : A → ℝ) (i j : I) :
    conj (root Q U l i j) = root Q U l j i := by
  rw [← root_mask, inner_conj_symm, mask_symm, root_mask]

theorem root_col (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    {l : A → ℝ} (hl : ∀ a, 0 ≤ l a) (i : I) :
    ∑ j, ‖root Q U l j i‖^2 = born Q U l i := by
  simp only [← root_mask, Q.sum_sq_norm_inner, mask_norm, Real.sq_sqrt (hl _)]
  refine sum_congr rfl fun a _ => ?_
  rw [← inner_conj_symm, RCLike.norm_conj]

theorem root_row (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    {l : A → ℝ} (hl : ∀ a, 0 ≤ l a) (i : I) :
    ∑ j, ‖root Q U l i j‖^2 = born Q U l i := by
  rw [← root_col Q U hl]
  exact sum_congr rfl fun j _ => by rw [← root_conj Q U l i j, RCLike.norm_conj]

theorem empty_row (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    {l : A → ℝ} (hl : ∀ a, 0 ≤ l a) {i : I} (hi : born Q U l i = 0) (j : I) :
    root Q U l i j = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg (s := (univ : Finset I))
    (fun j _ => sq_nonneg ‖root Q U l i j‖)).mp ((root_row Q U hl i).trans hi)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h j (mem_univ j)))

def ratio (p q : ℝ) := Real.sqrt (p/q)
def test (p q : ℝ) := if p = 0 then 1 else 1/ratio p q

theorem ratio_pos {p q : ℝ} (hp : 0 ≤ p) (hq : p ≠ 0 → 0 < q) (h : p ≠ 0) :
    0 < ratio p q :=
  Real.sqrt_pos.mpr (div_pos (lt_of_le_of_ne hp (Ne.symm h)) (hq h))

theorem ratio_mass {p q : ℝ} (hp : 0 ≤ p) (hq : p ≠ 0 → 0 < q) :
    (ratio p q)^2 * q = p := by
  by_cases h : p = 0
  · simp [h,ratio]
  unfold ratio
  rw [Real.sq_sqrt (div_nonneg hp (hq h).le), div_mul_cancel₀ _ (hq h).ne']

theorem test_pos {p q : ℝ} (hp : 0 ≤ p) (hq : p ≠ 0 → 0 < q) :
    0 < test p q := by
  unfold test
  split
  · exact one_pos
  exact one_div_pos.mpr (ratio_pos hp hq (by assumption))

theorem test_value {p q : ℝ} (hp : 0 ≤ p) (hq : p ≠ 0 → 0 < q) :
    (1 - Real.log (test p q))*p = p + p * (Real.log p - Real.log q)/2 := by
  by_cases h : p = 0
  · simp [h]
  rw [test, if_neg h, ratio, one_div, Real.log_inv, Real.log_sqrt
    (div_nonneg hp (hq h).le), Real.log_div h (hq h).ne']
  ring

theorem measurement_kernel (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hs : Supported U V l m) :
    let p := born Q U l
    let q := born Q V m
    let r := fun i => ratio (p i) (q i)
    2 * (∑ i, p i) - 2 * (∑ i, ∑ j, mean (r i) (r j) *
      pair (root Q U l i j) (root Q V m i j)) ≤ quantumD U V l m - classicalD p q := by
  intro p q r
  have hp := born_nonneg Q U hl
  have hq := measured_support Q hm hs
  let d := fun i => test (p i) (q i)
  have h0 (i : I) : 0 < d i := test_pos (hp i) (hq i)
  have h := response Q U V hl hm hs h0
  have he : (∑ i, (1 - Real.log (d i)) * p i) = (∑ i, p i) + classicalD p q/2 := by
    simp only [classicalD, sum_add_distrib, ← sum_div, d,
      show ∀ i, (1 - Real.log (test (p i) (q i))) * p i =
        p i + p i * (Real.log (p i) - Real.log (q i))/2 from
        fun i => test_value (hp i) (hq i)]
  have hc (i j : I) :
      mean (r i) (r j) * pair (root Q U l i j) (root Q V m i j) =
      slope (d i) (d j) * pair (root Q U l i j) (root Q V m i j) := by
    by_cases hi : p i = 0
    · simp [empty_row Q U hl hi j,pair]
    by_cases hj : p j = 0
    · have hz : root Q U l i j = 0 := by
        rw [← root_conj Q U l j i,empty_row Q U hl hj i,map_zero]
      simp [hz,pair]
    have hr : r i ≠ 0 := (ratio_pos (hp i) (hq i) hi).ne'
    have hr' : r j ≠ 0 := (ratio_pos (hp j) (hq j) hj).ne'
    rw [mean,if_neg (not_or.mpr ⟨hr,hr'⟩)]
    simp only [r,d,test,if_neg hi,if_neg hj]
  simp only [hc]
  simp only [p, q,root] at he ⊢
  linarith only [he,h]

theorem weighted_total (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    {l : A → ℝ} (hl : ∀ a, 0 ≤ l a) (r : I → ℝ) :
    (∑ i, ∑ j, (r i^2+r j^2)/2*‖root Q U l i j‖^2) =
      ∑ i, r i^2 * born Q U l i := by
  have h : (∑ i, ∑ j, r i^2*‖root Q U l i j‖^2) = ∑ i, r i^2*born Q U l i := by
    simp only [← mul_sum, root_row Q U hl]
  have h' : (∑ i, ∑ j, r j^2*‖root Q U l i j‖^2) = ∑ i, r i^2*born Q U l i := by
    rw [sum_comm]
    simp only [← mul_sum, root_col Q U hl]
  simp only [div_mul_eq_mul_div,add_mul,sum_add_distrib,← sum_div]
  linarith only [h,h']

theorem measurement_pairs (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hs : Supported U V l m) :
    let p := born Q U l
    let q := born Q V m
    let r := fun i => ratio (p i) (q i)
    (∑ i, ∑ j, (‖root Q U l i j‖^2 + (r i^2+r j^2)/2*‖root Q V m i j‖^2 -
      2*mean (r i) (r j) * pair (root Q U l i j) (root Q V m i j))) ≤
      quantumD U V l m - classicalD p q := by
  intro p q r
  have hq := measured_support Q hm hs
  have hw : (∑ i, r i^2 * q i) = ∑ i, p i :=
    sum_congr rfl fun i _ => ratio_mass (born_nonneg Q U hl i) (hq i)
  have h := measurement_kernel Q U V hl hm hs
  have hw' : (∑ i, ∑ j, (r i^2+r j^2)/2*‖root Q V m i j‖^2) = ∑ i, p i :=
    (weighted_total Q V hm r).trans hw
  simp only [sum_sub_distrib, sum_add_distrib,root_row Q U hl,
    mul_assoc (2:ℝ),← mul_sum,hw']
  linarith only [h]

/-- Dimension-free bound by the squared distance of the spectral roots
with measured likelihood correction on the right. All logs are natural. -/
theorem measured_gain (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hs : Supported U V l m) :
    let p := born Q U l
    let q := born Q V m
    let r := fun i => ratio (p i) (q i)
    (2-Real.sqrt 2) *
      (∑ i, ∑ j, ‖root Q U l i j - (r j : ℂ)*root Q V m i j‖^2) ≤
      quantumD U V l m - classicalD p q := by
  intro p q r
  have hr (i : I) : 0 ≤ r i := Real.sqrt_nonneg _
  let f := fun i j => ‖root Q U l i j - (r j : ℂ)*root Q V m i j‖^2
  have hswap (i j : I) :
      ‖root Q U l i j - (r i : ℂ)*root Q V m i j‖^2 = f j i := by
    unfold f
    rw [← RCLike.norm_conj (root Q U l i j - (r i : ℂ)*root Q V m i j),
      map_sub,map_mul,Complex.conj_ofReal,root_conj,root_conj]
  refine le_trans ?_ (measurement_pairs Q U V hl hm hs)
  have hh := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    sum_le_sum (s := (univ : Finset I)) fun j _ =>
      element (hr i) (hr j) (root Q U l i j) (root Q V m i j)
  apply le_trans (le_of_eq ?_) hh
  rw [show 2-Real.sqrt 2 = gain from rfl]
  change gain * (∑ i, ∑ j, f i j) = _
  simp only [hswap, ← mul_sum, ← sum_div, sum_add_distrib]
  have he := sum_comm (s := (univ : Finset I)) (t := (univ : Finset I)) (f := f)
  unfold f at *
  rw [← he]
  ring

end CQC.Entropy.Recovery
