import Battery.MomentCover
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Complex.ExponentialBounds

/-!
# Cover multipliers and the complex disk bound

The main estimates are `disk` and `disk_vector` for degree extrapolation,
`multiplier` for label weights on overlap supports, and `compose_disk`
for the rational compression with degree-bounded numerators.
-/

/-!
## Extrapolation from a real interval to the complex unit disk

After composing with the Joukowski map and multiplying by the degree power,
a polynomial extends holomorphically across the origin. Maximum modulus on
the resulting disk gives the required dimension-independent bound.
-/

open Metric Set
open scoped ComplexConjugate

namespace Battery.Moment

noncomputable section

def joukowski (w : ℂ) : ℂ := (w + w⁻¹) / 2

theorem joukowski_mul {w : ℂ} (hw : w ≠ 0) : w * joukowski w = (w ^ 2 + 1) / 2 := by
  rw [joukowski, ← mul_div_assoc, mul_add, mul_inv_cancel₀ hw, sq]

theorem joukowski_unit {w : ℂ} (hw : ‖w‖ = 1) : joukowski w = (w.re : ℂ) := by
  rw [joukowski, Complex.inv_eq_conj hw, ← Complex.re_eq_add_conj]

/-- Of two reciprocal roots, one lies in the closed unit disk. -/
private theorem root_pair (z : ℂ) :
    ∃ w v : ℂ, w * v = 1 ∧ w + v = 2 * z ∧ ‖w‖ ≤ 1 := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = z ^ 2 - 1 :=
    ⟨_, Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)⟩
  have h : (z - s) * (z + s) = 1 := by
    rw [mul_comm, ← sq_sub_sq, hs]
    ring
  by_cases hsmall : ‖z - s‖ ≤ 1
  · exact ⟨z - s, z + s, h, by ring, hsmall⟩
  · refine ⟨z + s, z - s, (mul_comm _ _).trans h, by ring, ?_⟩
    by_contra! hbig
    have hm := one_lt_mul_of_lt_of_le (lt_of_not_ge hsmall) hbig.le
    rw [← norm_mul, h, norm_one] at hm
    exact (lt_irrefl _ hm)

/-- Every point in the unit disk has an inner Joukowski preimage whose
reciprocal has norm at most three. -/
theorem joukowski_preimage {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ ‖w⁻¹‖ ≤ 3 ∧ joukowski w = z := by
  obtain ⟨w, v, hv, h, hw⟩ := root_pair z
  have hw0 : w ≠ 0 := by
    intro hw0
    simp [hw0] at hv
  have hi : w⁻¹ = v := by
    calc
      w⁻¹ = w⁻¹ * (w * v) := by rw [hv, mul_one]
      _ = v := by rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  refine ⟨w, hw0, hw, ?_, ?_⟩
  · rw [hi]
    calc
      ‖v‖ = ‖2 * z - w‖ := by rw [← h, add_sub_cancel_left]
      _ ≤ ‖2 * z‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  · rw [joukowski, hi, h]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Extrapolation given a holomorphic extension of the transformed function.
This also handles vector-valued products directly. -/
theorem extrapolate {F G : ℂ → E} {d : ℕ} {K : ℝ}
    (hd : Differentiable ℂ G)
    (heq : ∀ w : ℂ, w ≠ 0 → G w = w ^ d • F (joukowski w))
    (h : ∀ t : ℝ, |t| ≤ 1 → ‖F (t : ℂ)‖ ≤ K)
    {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    ‖F (joukowski w)‖ ≤ ‖w⁻¹‖ ^ d * K := by
  have hG : ‖G w‖ ≤ K := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := 1)) hd.diffContOnCl ?_ ?_
    · rw [frontier_ball _ one_ne_zero]
      intro u hu
      have hu1 : ‖u‖ = 1 := by simpa [mem_sphere] using hu
      have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu1]; exact zero_lt_one)
      rw [heq u hu0, norm_smul, norm_pow, hu1, one_pow, one_mul, joukowski_unit hu1]
      exact h u.re ((Complex.abs_re_le_norm _).trans_eq hu1)
    · rw [closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right]
      exact hw1
  calc
    ‖F (joukowski w)‖ = ‖(w⁻¹) ^ d • G w‖ := by
      rw [heq w hw, ← mul_smul, ← mul_pow, inv_mul_cancel₀ hw, one_pow, one_smul]
    _ ≤ ‖w⁻¹‖ ^ d * K := by
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_left hG (by positivity)

private def transform (P : Polynomial ℂ) (d : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (d + 1), P.coeff n * w ^ (d - n) * ((w ^ 2 + 1) / 2) ^ n

private theorem transform_eq {P : Polynomial ℂ} {d : ℕ} (hd : P.natDegree ≤ d)
    (w : ℂ) (hw : w ≠ 0) :
    transform P d w = w ^ d • P.eval (joukowski w) := by
  rw [transform, smul_eq_mul, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnd : n ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  rw [← joukowski_mul hw, mul_pow]
  calc
    _ = (w ^ (d - n) * w ^ n) * (P.coeff n * joukowski w ^ n) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hnd]

private theorem transform_diff (P : Polynomial ℂ) (d : ℕ) :
    Differentiable ℂ (transform P d) := by
  unfold transform
  apply Differentiable.sum
  intro n _
  exact ((differentiable_const _).mul (differentiable_id.pow _)).mul
    ((((differentiable_id.pow 2).add_const _).div_const _).pow _)

private theorem disk_of_transform {F G : ℂ → E} {d : ℕ} {K : ℝ}
    (hd : Differentiable ℂ G)
    (heq : ∀ w : ℂ, w ≠ 0 → G w = w ^ d • F (joukowski w))
    (h : ∀ t : ℝ, |t| ≤ 1 → ‖F (t : ℂ)‖ ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖F z‖ ≤ (3 : ℝ) ^ d * K := by
  obtain ⟨w, hw, hw1, hwinv, hwz⟩ := joukowski_preimage hz
  have hK : 0 ≤ K := (norm_nonneg _).trans (h 0 (by norm_num))
  rw [← hwz]
  exact (extrapolate (F := F) hd heq h hw hw1).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hwinv d) hK)

set_option maxHeartbeats 800000 in
/-- Degree-`d` scalar polynomial extrapolation with cost `3^d`. -/
theorem disk {P : Polynomial ℂ} {d : ℕ} {K : ℝ} (hd : P.natDegree ≤ d)
    (h : ∀ t : ℝ, |t| ≤ 1 → ‖P.eval (t : ℂ)‖ ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ (3 : ℝ) ^ d * K :=
  disk_of_transform (E := ℂ) (F := fun t => P.eval t) (G := transform P d)
    (d := d) (K := K) (transform_diff P d) (transform_eq hd) h hz

/-- Vector-valued version. Only scalar polynomiality under linear functionals
is needed. The estimate is uniform in the dimension of the target. -/
theorem disk_vector {F : ℂ → E} {d : ℕ} {K : ℝ}
    (hd : ∀ L : E →L[ℂ] ℂ, ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ ∀ z, L (F z) = P.eval z)
    (h : ∀ t : ℝ, |t| ≤ 1 → ‖F (t : ℂ)‖ ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖F z‖ ≤ (3 : ℝ) ^ d * K := by
  rcases eq_or_ne (F z) 0 with hz0 | hz0
  · have hK : 0 ≤ K := (norm_nonneg _).trans (h 0 (by norm_num))
    rw [hz0, norm_zero]
    positivity
  obtain ⟨L, hL, hLz⟩ := exists_dual_vector ℂ _ hz0
  obtain ⟨P, hP, hPeq⟩ := hd L
  have hp : ∀ t : ℝ, |t| ≤ 1 → ‖P.eval (t : ℂ)‖ ≤ K := by
    intro t ht
    rw [← hPeq]
    exact (L.le_of_opNorm_le hL.le (F t)).trans (by simpa using h t ht)
  have hb := disk hP hp hz
  rwa [← hPeq, hLz, RCLike.norm_ofReal, abs_norm] at hb

end
end Battery.Moment

/-!
## Extrapolating a multi-affine site polynomial

The count that enters the exponent is the maximum size of a site support.
There is no degree cutoff on the number of incident labels. Two fixed
Joukowski preimages suffice for the real and imaginary directions.
-/

namespace Battery.Moment

noncomputable section

variable {α β ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def siteTransform (S : Finset β) (Y : β → Finset α) (C : β → E)
    (A B : α → ℂ) (q : ℕ) (w : ℂ) : E :=
  ∑ b ∈ S, (w ^ (q - (Y b).card) *
    ∏ i ∈ Y b, (w * A i + ((w ^ 2 + 1) / 2) * B i)) • C b

private theorem siteTransform_diff (S : Finset β) (Y : β → Finset α) (C : β → E)
    (A B : α → ℂ) (q : ℕ) :
    Differentiable ℂ (siteTransform S Y C A B q) := by
  unfold siteTransform
  apply Differentiable.sum
  intro b _
  have hd : Differentiable ℂ (fun w : ℂ =>
      ∏ i ∈ Y b, (w * A i + ((w ^ 2 + 1) / 2) * B i)) := by
    apply diff_prod
    intro i _
    exact (differentiable_id.mul_const _).add
      ((((differentiable_id.pow 2).add_const _).div_const _).mul_const _)
  exact ((differentiable_id.pow _).mul hd).smul_const _

private theorem siteTransform_eq (S : Finset β) (Y : β → Finset α) (C : β → E)
    {q : ℕ} (hq : ∀ b ∈ S, (Y b).card ≤ q)
    (A B : α → ℂ) (x : ℂ → α → ℂ) (hx : ∀ t i, x t i = A i + t * B i)
    (w : ℂ) (hw : w ≠ 0) :
    siteTransform S Y C A B q w = w ^ q • siteSum S Y C (x (joukowski w)) := by
  rw [siteTransform, siteSum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have heq (i : α) :
      w * A i + ((w ^ 2 + 1) / 2) * B i = w * x (joukowski w) i := by
    rw [hx, mul_add, ← mul_assoc w, joukowski_mul hw]
  simp only [heq, Finset.prod_mul_distrib, Finset.prod_const, ← mul_smul]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hq b hb)]

/-- The analytic continuation in any affine line costs at most `81^q`
at a Joukowski preimage of norm `1/81`. -/
theorem site_line (S : Finset β) (Y : β → Finset α) (C : β → E)
    {q : ℕ} (hq : ∀ b ∈ S, (Y b).card ≤ q)
    (A B : α → ℂ) (x : ℂ → α → ℂ) (hx : ∀ t i, x t i = A i + t * B i)
    {K : ℝ} (h : ∀ t : ℝ, |t| ≤ 1 → ‖siteSum S Y C (x (t : ℂ))‖ ≤ K)
    {w : ℂ} (hw : ‖w‖ = (81 : ℝ)⁻¹) :
    ‖siteSum S Y C (x (joukowski w))‖ ≤ (81 : ℝ) ^ q * K := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
  have hw1 : ‖w‖ ≤ 1 := by rw [hw]; norm_num
  have hb := extrapolate (F := fun z => siteSum S Y C (x z))
    (siteTransform_diff S Y C A B q) (siteTransform_eq S Y C hq A B x hx) h hw0 hw1
  rwa [norm_inv, hw, inv_inv] at hb

private def slopeRe (z : ℂ) : ℝ := (z.re - 1 / 2) * 81 / 3281
private def slopeIm (z : ℂ) : ℝ := z.im * 81 / 3280
private def tilt (z a b : ℂ) : ℂ :=
  1 / 2 + a * (slopeRe z : ℂ) + b * (slopeIm z : ℂ)

private theorem exp_two_le_nine : Real.exp 2 ≤ 9 := by
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  exact (mul_self_le_mul_self (Real.exp_pos _).le he).trans (by norm_num)

private theorem tilt_real {z : ℂ} (hz : ‖z‖ ≤ Real.exp 2)
    {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    1 / 2 + a * slopeRe z + b * slopeIm z ∈ Set.Icc (0 : ℝ) 1 := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans (hz.trans exp_two_le_nine))
  have him := abs_le.mp ((Complex.abs_im_le_norm z).trans (hz.trans exp_two_le_nine))
  have hR : |slopeRe z| ≤ 1 / 4 := by
    unfold slopeRe
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hI : |slopeIm z| ≤ 1 / 4 := by
    unfold slopeIm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hA : |a * slopeRe z| ≤ 1 / 4 := by
    rw [abs_mul]
    exact (mul_le_mul ha hR (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hB : |b * slopeIm z| ≤ 1 / 4 := by
    rw [abs_mul]
    exact (mul_le_mul hb hI (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [abs_le] at hA hB
  exact ⟨by linarith, by linarith⟩

private theorem tilt_eval (z : ℂ) :
    tilt z (joukowski 81⁻¹) (joukowski (81 * Complex.I)⁻¹) = z := by
  have h1 : joukowski 81⁻¹ = 3281 / 81 := by
    rw [joukowski, inv_inv]
    ring
  have h2 : joukowski (81 * Complex.I)⁻¹ = 3280 / 81 * Complex.I := by
    rw [joukowski, inv_inv, mul_inv_rev, Complex.inv_I]
    ring
  rw [h1, h2, tilt, slopeRe, slopeIm]
  push_cast
  calc
    _ = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by ring
    _ = z := Complex.re_add_im z

/-- A degree-`q` site polynomial bounded on the real cube remains bounded
by `(81²)^q` times the same constant on the complex polydisk of radius `exp 2`. -/
theorem site_complex (S : Finset β) (Y : β → Finset α) (C : β → E)
    {q : ℕ} (hq : ∀ b ∈ S, (Y b).card ≤ q)
    {K : ℝ} (h : ∀ t : α → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      ‖siteSum S Y C (fun i => (t i : ℂ))‖ ≤ K)
    (x : α → ℂ) (hx : ∀ i, ‖x i‖ ≤ Real.exp 2) :
    ‖siteSum S Y C x‖ ≤ ((81 : ℝ) ^ 2) ^ q * K := by
  let u : ℂ := 81⁻¹
  let v : ℂ := (81 * Complex.I)⁻¹
  have hu : ‖u‖ = (81 : ℝ)⁻¹ := by simp [u]
  have hv : ‖v‖ = (81 : ℝ)⁻¹ := by simp [v, norm_mul]
  have h1 (b : ℝ) (hb : |b| ≤ 1) :
      ‖siteSum S Y C (fun i => tilt (x i) (joukowski u) b)‖ ≤ (81 : ℝ) ^ q * K := by
    refine site_line S Y C hq
      (fun i => 1 / 2 + (b : ℂ) * (slopeIm (x i) : ℂ))
      (fun i => (slopeRe (x i) : ℂ)) (fun a i => tilt (x i) a b) ?_ ?_ hu
    · intro t i
      unfold tilt
      ring
    · intro a ha
      have ht := h (fun i => 1 / 2 + a * slopeRe (x i) + b * slopeIm (x i))
        (fun i => tilt_real (hx i) ha hb)
      simpa [tilt] using ht
  have h2 := site_line S Y C hq
    (fun i => 1 / 2 + joukowski u * (slopeRe (x i) : ℂ))
    (fun i => (slopeIm (x i) : ℂ)) (fun b i => tilt (x i) (joukowski u) b)
    (fun _ _ => rfl) h1 hv
  simp only [u, v, tilt_eval] at h2
  rwa [sq, mul_pow, mul_assoc]

variable [DecidableEq α]

/-- General multiplier inequality from the real site contraction property. -/
theorem multiplier_of_real (S : Finset β) (Y : β → Finset α) (C : β → E)
    (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ)
    {q : ℕ} (hq : ∀ b ∈ S, (Y b).card ≤ q)
    (hload : ∀ i, ∑ j ∈ J.filter (fun j => i ∈ U j), ‖m j - 1‖ ≤ 1)
    {K : ℝ} (h : ∀ t : α → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      ‖siteSum S Y C (fun i => (t i : ℂ))‖ ≤ K) :
    ‖∑ b ∈ S, cover J U m (Y b) • C b‖ ≤ ((81 : ℝ) ^ 2) ^ q * K := by
  apply contract_cover
  intro x hx
  exact site_complex S Y C hq h x
    (fun i => (hx i).trans (siteRadius_le_exp J U m i (hload i)))

end
end Battery.Moment

/-!
## The finite cover multiplier theorem

A bound on the sums retained by a subset of sites gives the real-cube
hypothesis by interpolation one coordinate at a time. Together with the
analytic estimates this yields the dimension-independent cover bound.
-/

namespace Battery.Moment

noncomputable section

variable {α β ι E : Type*} [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem prod_update (T : Finset α) (x : α → ℝ) (i : α) (v : ℝ) :
    (∏ j ∈ T, (Function.update x i v j : ℂ)) =
      if i ∈ T then (v : ℂ) * ∏ j ∈ T.erase i, (x j : ℂ)
      else ∏ j ∈ T, (x j : ℂ) := by
  split_ifs with hi
  · rw [← Finset.mul_prod_erase _ _ hi, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by
      rintro rfl
      exact hi hj
    rw [Function.update_of_ne hji]

/-- A site polynomial is affine in each individual site variable. -/
theorem siteSum_affine (S : Finset β) (Y : β → Finset α) (C : β → E)
    (x : α → ℝ) (i : α) :
    siteSum S Y C (fun j => (x j : ℂ)) =
      (x i : ℂ) • siteSum S Y C (fun j => (Function.update x i 1 j : ℂ)) +
      ((1 - x i : ℝ) : ℂ) • siteSum S Y C (fun j => (Function.update x i 0 j : ℂ)) := by
  simp only [siteSum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [prod_update, prod_update, ← mul_smul, ← mul_smul, ← add_smul]
  congr 1
  push_cast
  by_cases hi : i ∈ Y b
  · rw [if_pos hi, if_pos hi, ← Finset.mul_prod_erase _ _ hi]
    ring
  · rw [if_neg hi, if_neg hi]
    ring

private theorem corner_bound (S : Finset β) (Y : β → Finset α) (C : β → E) {K : ℝ}
    (h : ∀ A : Finset α, ‖∑ b ∈ S.filter (fun b => Y b ⊆ A), C b‖ ≤ K)
    (x : α → ℝ) (hx : ∀ b ∈ S, ∀ i ∈ Y b, x i = 0 ∨ x i = 1) :
    ‖siteSum S Y C (fun i => (x i : ℂ))‖ ≤ K := by
  let A := (S.biUnion Y).filter (fun i => x i = 1)
  have heq : siteSum S Y C (fun i => (x i : ℂ)) =
      ∑ b ∈ S.filter (fun b => Y b ⊆ A), C b := by
    rw [siteSum, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro b hb
    split_ifs with hs
    · have hp : (∏ i ∈ Y b, (x i : ℂ)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        rw [(Finset.mem_filter.mp (hs hi)).2, Complex.ofReal_one]
      rw [hp, one_smul]
    · obtain ⟨i, hi, hiA⟩ := Finset.not_subset.mp hs
      have hi0 : x i = 0 := (hx b hb i hi).resolve_right fun h1 =>
        hiA (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hb, hi⟩, h1⟩)
      have hp : (∏ i ∈ Y b, (x i : ℂ)) = 0 :=
        Finset.prod_eq_zero hi (by rw [hi0, Complex.ofReal_zero])
      rw [hp, zero_smul]
  rw [heq]
  exact h A

private theorem cube_aux (S : Finset β) (Y : β → Finset α) (C : β → E) {K : ℝ}
    (h : ∀ A : Finset α, ‖∑ b ∈ S.filter (fun b => Y b ⊆ A), C b‖ ≤ K)
    (T : Finset α) (x : α → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hfix : ∀ b ∈ S, ∀ i ∈ Y b, i ∉ T → x i = 0 ∨ x i = 1) :
    ‖siteSum S Y C (fun i => (x i : ℂ))‖ ≤ K := by
  induction T using Finset.induction_on generalizing x with
  | empty =>
    exact corner_bound S Y C h x fun b hb i hi => hfix b hb i hi (by simp)
  | @insert i T _ ih =>
    have he (v : ℝ) (hv : v = 0 ∨ v = 1) :
        ‖siteSum S Y C (fun j => (Function.update x i v j : ℂ))‖ ≤ K := by
      apply ih
      · intro j
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          rcases hv with rfl | rfl <;> simp
        · rw [Function.update_of_ne hji]
          exact hx j
      · intro b hb j hj hjT
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
          exact hv
        · rw [Function.update_of_ne hji]
          exact hfix b hb j hj (by simp [hji, hjT])
    have hi0 := (hx i).1
    have hi1 := sub_nonneg.mpr (hx i).2
    rw [siteSum_affine S Y C x i]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hi0, abs_of_nonneg hi1]
    exact (add_le_add (mul_le_mul_of_nonneg_left (he 1 (Or.inr rfl)) hi0)
      (mul_le_mul_of_nonneg_left (he 0 (Or.inl rfl)) hi1)).trans_eq (by ring)

/-- On the real cube, deleting subsets of sites controls the entire site
polynomial. No global finiteness assumption on the site type is needed. -/
theorem cube (S : Finset β) (Y : β → Finset α) (C : β → E) {K : ℝ}
    (h : ∀ A : Finset α, ‖∑ b ∈ S.filter (fun b => Y b ⊆ A), C b‖ ≤ K)
    (x : α → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ‖siteSum S Y C (fun i => (x i : ℂ))‖ ≤ K :=
  cube_aux S Y C h (S.biUnion Y) x hx fun b hb _i hi hnot =>
    (hnot (Finset.mem_biUnion.mpr ⟨b, hb, hi⟩)).elim

/-- Cover multipliers of unit incidence load cost at most `(81²)^q`.
Supports may be repeated and labels need not be disjoint. The hypothesis
bounds the norm of each retained sum, with cancellation among its terms. -/
theorem multiplier (S : Finset β) (Y : β → Finset α) (C : β → E)
    (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ)
    {q : ℕ} (hq : ∀ b ∈ S, (Y b).card ≤ q)
    (hload : ∀ i, ∑ j ∈ J.filter (fun j => i ∈ U j), ‖m j - 1‖ ≤ 1)
    {K : ℝ} (h : ∀ A : Finset α, ‖∑ b ∈ S.filter (fun b => Y b ⊆ A), C b‖ ≤ K) :
    ‖∑ b ∈ S, cover J U m (Y b) • C b‖ ≤ ((81 : ℝ) ^ 2) ^ q * K :=
  multiplier_of_real S Y C J U m hq hload (cube S Y C h)

end
end Battery.Moment

/-!
## Clearing denominators and returning to the flag compression

The polynomial numerators can grow on the disk. The forward multiplier is
only needed for real arguments, while the inverse multiplier is used on the
whole disk. Both estimates preserve the norm bound on retained support sums.
-/

namespace Battery.Moment

noncomputable section

variable {α β ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Weak polynomiality of fixed degree is closed under arbitrary finite sums. -/
theorem polynomial_sum (S : Finset β) (G : ℂ → β → E) {d : ℕ}
    (h : ∀ b ∈ S, ∀ L : E →L[ℂ] ℂ,
      ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ ∀ z, L (G z b) = P.eval z)
    (L : E →L[ℂ] ℂ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ ∀ z, L (∑ b ∈ S, G z b) = P.eval z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert b S hb ih =>
    obtain ⟨P, hP, hPeq⟩ := h b (Finset.mem_insert_self _ _) L
    obtain ⟨Q, hQ, hQeq⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    refine ⟨P + Q, Polynomial.natDegree_add_le_of_degree_le hP hQ, ?_⟩
    intro z
    rw [Finset.sum_insert hb, map_add, Polynomial.eval_add, hPeq, hQeq]

variable [DecidableEq α]

theorem cover_inv (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ) (A : Finset α) :
    cover J U (fun j => (m j)⁻¹) A = (cover J U m A)⁻¹ := by
  rw [cover_eq_prod, cover_eq_prod, Finset.prod_inv_distrib]

theorem cover_ne_zero (J : Finset ι) (U : ι → Finset α) (m : ι → ℂ)
    (hm : ∀ j ∈ J, m j ≠ 0) (A : Finset α) : cover J U m A ≠ 0 := by
  rw [cover_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => hm j (Finset.mem_filter.mp hj).1

/-- A convenient exponential form of the absolute constant. -/
theorem growth_le_exp (q : ℕ) : ((81 : ℝ) ^ 4 * 9) ^ q ≤ Real.exp (20 * q) := by
  have h : 27 / 10 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he : (81 : ℝ) ^ 4 * 9 ≤ Real.exp 20 := by
    calc
      _ ≤ ((27 : ℝ) / 10) ^ 20 := by norm_num
      _ ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h _
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  rw [mul_comm (20 : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) he q

/-- Real contraction on every retained support sum, a degree-`2q`
numerator, and the two incidence estimates imply the full disk bound. -/
theorem compose_disk (S : Finset β) (Y : β → Finset α) (J : Finset ι)
    (U : ι → Finset α) (m : ℂ → ι → ℂ) (F G : ℂ → β → E)
    {q : ℕ} (hq : ∀ b ∈ S, (Y b).card ≤ q) {K : ℝ}
    (hreal : ∀ t : ℝ, |t| ≤ 1 → ∀ A : Finset α,
      ‖∑ b ∈ S.filter (fun b => Y b ⊆ A), F (t : ℂ) b‖ ≤ K)
    (hpoly : ∀ b ∈ S, ∀ L : E →L[ℂ] ℂ,
      ∃ P : Polynomial ℂ, P.natDegree ≤ 2 * q ∧ ∀ z, L (G z b) = P.eval z)
    (heq : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ b ∈ S, G z b = cover J U (m z) (Y b) • F z b)
    (hne : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ j ∈ J, m z j ≠ 0)
    (hload : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ i, ∑ j ∈ J.filter (fun j => i ∈ U j), ‖m z j - 1‖ ≤ 1)
    (hinv : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ i, ∑ j ∈ J.filter (fun j => i ∈ U j), ‖(m z j)⁻¹ - 1‖ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑ b ∈ S, F z b‖ ≤ ((81 : ℝ) ^ 4 * 9) ^ q * K := by
  have hforward (A : Finset α) (t : ℝ) (ht : |t| ≤ 1) :
      ‖∑ b ∈ S.filter (fun b => Y b ⊆ A), G (t : ℂ) b‖ ≤ ((81 : ℝ) ^ 2) ^ q * K := by
    have ht' : ‖(t : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    let T := S.filter (fun b => Y b ⊆ A)
    have hTS : T ⊆ S := Finset.filter_subset _ _
    have hsum : (∑ b ∈ T, G t b) = ∑ b ∈ T, cover J U (m t) (Y b) • F t b :=
      Finset.sum_congr rfl fun b hb => heq _ ht' b (hTS hb)
    rw [hsum]
    apply multiplier T Y (F t) J U (m t) (fun b hb => hq b (hTS hb)) (hload _ ht')
    intro B
    simpa only [T, Finset.filter_filter, Finset.subset_inter_iff] using hreal t ht (A ∩ B)
  have hdisk (A : Finset α) :
      ‖∑ b ∈ S.filter (fun b => Y b ⊆ A), G z b‖ ≤
        (3 : ℝ) ^ (2 * q) * (((81 : ℝ) ^ 2) ^ q * K) := by
    let T := S.filter (fun b => Y b ⊆ A)
    have hTS : T ⊆ S := Finset.filter_subset _ _
    exact disk_vector (F := fun w => ∑ b ∈ T, G w b)
      (polynomial_sum T G (fun b hb => hpoly b (hTS hb))) (hforward A) hz
  have hback (b : β) (hb : b ∈ S) :
      F z b = cover J U (fun j => (m z j)⁻¹) (Y b) • G z b := by
    rw [heq z hz b hb, cover_inv, ← mul_smul, inv_mul_cancel₀
      (cover_ne_zero J U (m z) (hne z hz) _), one_smul]
  rw [Finset.sum_congr rfl hback]
  apply (multiplier S Y (G z) J U (fun j => (m z j)⁻¹) hq (hinv z hz) hdisk).trans_eq
  rw [pow_mul, show (81 : ℝ) ^ 4 * 9 = (81 ^ 2) * (3 ^ 2) * (81 ^ 2) by norm_num,
    mul_pow, mul_pow]
  ring

end
end Battery.Moment

-- These two statements cover the complete disk estimate and its absolute constant.
#print axioms Battery.Moment.compose_disk
#print axioms Battery.Moment.growth_le_exp
