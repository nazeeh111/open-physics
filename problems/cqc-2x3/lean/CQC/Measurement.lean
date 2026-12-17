import CQC.LogComparison
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Data processing for projective measurements of finite-dimensional
complex states. Inputs are spectral resolutions, allowing a partial
orthonormal family for the input. Eigenvalues can be zero. -/

noncomputable section
namespace CQC.Entropy
open Finset Set
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

def born (Q : OrthonormalBasis I ℂ E) (u : A → E) (l : A → ℝ) (i : I) : ℝ :=
  ∑ a, l a * ‖⟪Q i,u a⟫_ℂ‖^2

theorem born_nonneg (Q : OrthonormalBasis I ℂ E) (u : A → E) {l : A → ℝ}
    (hl : ∀ a, 0 ≤ l a) (i : I) : 0 ≤ born Q u l i :=
  sum_nonneg fun a _ => mul_nonneg (hl a) (sq_nonneg _)

theorem born_sum (Q : OrthonormalBasis I ℂ E) {u : A → E} (hu : Orthonormal ℂ u)
    (l : A → ℝ) : ∑ i, born Q u l i = ∑ a, l a := by
  unfold born
  rw [sum_comm]
  simp only [← mul_sum, Q.sum_sq_norm_inner, hu.1, one_pow, mul_one]

def mask (Q : OrthonormalBasis I ℂ E) (d : I → ℝ) (v : E) : E :=
  ∑ i, ((d i : ℂ)*⟪Q i,v⟫_ℂ) • Q i

theorem mask_inner (Q : OrthonormalBasis I ℂ E) (d : I → ℝ) (v : E) (i : I) :
    ⟪Q i,mask Q d v⟫_ℂ = (d i : ℂ)*⟪Q i,v⟫_ℂ :=
  Q.orthonormal.inner_right_fintype (fun j => (d j : ℂ)*⟪Q j,v⟫_ℂ) i

theorem mask_symm (Q : OrthonormalBasis I ℂ E) (d : I → ℝ) (v w : E) :
    ⟪mask Q d v,w⟫_ℂ = ⟪v,mask Q d w⟫_ℂ := by
  rw [← Q.sum_inner_mul_inner, ← Q.sum_inner_mul_inner v]
  refine sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (mask Q d v) (Q i), mask_inner, mask_inner, map_mul,
    Complex.conj_ofReal, inner_conj_symm]
  ring

theorem mask_pair (Q : OrthonormalBasis I ℂ E) (d : I → ℝ) (v : E) :
    (⟪v,mask Q d v⟫_ℂ).re = ∑ i, d i * ‖⟪Q i,v⟫_ℂ‖^2 := by
  rw [← Q.sum_inner_mul_inner, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mask_inner, ← inner_conj_symm v]
  rw [mul_left_comm, Complex.conj_mul']
  norm_cast

theorem mask_norm (Q : OrthonormalBasis I ℂ E) (d : I → ℝ) (v : E) :
    ‖mask Q d v‖^2 = ∑ i, d i ^ 2 * ‖⟪Q i,v⟫_ℂ‖^2 := by
  rw [← Q.sum_sq_norm_inner]
  simp only [mask_inner, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem weighted_sum (Q : OrthonormalBasis I ℂ E) (u : A → E)
    (l : A → ℝ) (d : I → ℝ) :
    (∑ a, l a * ∑ i, d i * ‖⟪Q i,u a⟫_ℂ‖^2) = ∑ i, born Q u l i * d i := by
  simp only [born, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  ring

/-- The entrywise variational inequality in the two spectral bases. -/
theorem modular_entry {t l m : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ l)
    (hm : 0 ≤ m) (z w : ℂ) :
    2 * l * (conj z * w).re - (1-t)*l*‖w‖^2 - t*m*‖w‖^2 ≤
      l*‖z‖^2 / mix t (m/l) := by
  rcases hl.eq_or_lt with h | h
  · subst l
    simp only [mul_zero, zero_mul, sub_zero, zero_div, zero_sub, neg_nonpos]
    exact mul_nonneg (mul_nonneg ht.1.le hm) (sq_nonneg _)
  have hp := mix_pos ht (div_nonneg hm hl)
  have ha : (conj z * w).re ≤ ‖z‖*‖w‖ := by
    simpa only [norm_mul, RCLike.norm_conj] using Complex.re_le_norm (conj z * w)
  have hb : (1-t)*l + t*m = l*mix t (m/l) := by
    unfold mix
    field_simp
  rw [le_div_iff₀ hp]
  have hh : 0 ≤ 2*l*mix t (m/l) := by positivity
  linarith only [mul_le_mul_of_nonneg_left ha hh,
    mul_nonneg hl (sq_nonneg (‖z‖ - mix t (m/l) * ‖w‖)),
    congrArg (fun a => a * mix t (m/l) * ‖w‖^2) hb]


def weights (u : A → E) (V : OrthonormalBasis B ℂ E) (l : A → ℝ) (j : A × B) : ℝ :=
  l j.1 * ‖⟪V j.2,u j.1⟫_ℂ‖^2

theorem weights_sum {u : A → E} (hu : Orthonormal ℂ u)
    (V : OrthonormalBasis B ℂ E) (l : A → ℝ) :
    ∑ j, weights u V l j = ∑ a, l a := by
  simp only [Fintype.sum_prod_type, weights, ← mul_sum, V.sum_sq_norm_inner, hu.1,
    one_pow, mul_one]

private theorem masked_bessel (Q : OrthonormalBasis I ℂ E) {u : A → E}
    (hu : Orthonormal ℂ u) (V : OrthonormalBasis B ℂ E) {m : B → ℝ} (hm : ∀ b, 0 ≤ m b)
    (d : I → ℝ) :
    (∑ a, ∑ b, m b * ‖⟪V b,mask Q d (u a)⟫_ℂ‖^2) ≤
      ∑ i, born Q V m i * (d i)^2 := by
  rw [sum_comm, ← weighted_sum]
  apply sum_le_sum
  intro b _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hm b)
  refine le_trans ?_ (mask_norm Q d (V b)).le
  refine le_trans ?_ (hu.sum_inner_products_le (s := Finset.univ) (mask Q d (V b)))
  apply le_of_eq
  refine sum_congr rfl fun a _ => ?_
  rw [← mask_symm, ← inner_conj_symm, RCLike.norm_conj]

theorem modular_bound (Q : OrthonormalBasis I ℂ E) {u : A → E}
    (hu : Orthonormal ℂ u) (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (d : I → ℝ) :
    (∑ i, (2 * born Q u l i * d i -
      ((1-t) * born Q u l i + t * born Q V m i) * (d i)^2)) ≤
      curve (weights u V l) (fun j => m j.2 / l j.1) t := by
  let w := fun a => mask Q d (u a)
  let r := fun a b => (conj ⟪V b,u a⟫_ℂ * ⟪V b,w a⟫_ℂ).re
  let q := fun a b => ‖⟪V b,w a⟫_ℂ‖^2
  have hcross :
      (∑ a, ∑ b, l a * r a b) = ∑ i, born Q u l i * d i := by
    rw [← weighted_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, ← mask_pair]
    simp only [r, w, inner_conj_symm, ← Complex.re_sum, V.sum_inner_mul_inner]
  have hsq : (∑ a, ∑ b, l a * q a b) = ∑ i, born Q u l i * (d i)^2 := by
    rw [← weighted_sum]
    simp only [q, w, ← mul_sum, V.sum_sq_norm_inner, mask_norm]
  have hb : (∑ a, ∑ b, m b * q a b) ≤ ∑ i, born Q V m i * (d i)^2 :=
    masked_bessel Q hu V hm d
  have hc : (∑ a, ∑ b, (2*(l a*r a b) - (1-t)*(l a*q a b) - t*(m b*q a b))) ≤
      curve (weights u V l) (fun j => m j.2 / l j.1) t := by
    rw [curve, Fintype.sum_prod_type]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    simpa only [r, q, weights, mul_assoc] using
      modular_entry ht (hl a) (hm b) ⟪V b,u a⟫_ℂ ⟪V b,w a⟫_ℂ
  simp only [sum_sub_distrib, ← mul_sum] at hc
  simp only [← mul_sum] at hcross hsq
  rw [hcross, hsq] at hc
  refine le_trans ?_ hc
  calc
    _ = 2 * (∑ i, born Q u l i * d i) - (1-t) * (∑ i, born Q u l i * (d i)^2)
        - t * (∑ i, born Q V m i * (d i)^2) := by
          simp only [add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum]
          ring
    _ ≤ _ := sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hb ht.1.le)

private theorem maximize_test {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    let d := x/((1-t)*x+t*y)
    x / mix t (y/x) = 2*x*d-((1-t)*x+t*y)*d^2 := by
  dsimp only
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have hz : 0 < (1-t)*x+t*y :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) h) (mul_nonneg ht.1.le hy)
  have hh : mix t (y/x) = ((1-t)*x+t*y)/x := by
    unfold mix
    field_simp
  rw [hh]
  field_simp
  ring

theorem resolvent_measurement (Q : OrthonormalBasis I ℂ E) {u : A → E}
    (hu : Orthonormal ℂ u) (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    curve (born Q u l) (fun i => born Q V m i / born Q u l i) t ≤
      curve (weights u V l) (fun j => m j.2 / l j.1) t := by
  refine le_trans (le_of_eq ?_) (modular_bound Q hu V hl hm ht
    (fun i => born Q u l i / ((1-t)*born Q u l i + t * born Q V m i)))
  exact sum_congr rfl fun i _ => maximize_test (born_nonneg Q u hl i) (born_nonneg Q V hm i) ht


def Supported (u : A → E) (V : OrthonormalBasis B ℂ E) (l : A → ℝ) (m : B → ℝ) : Prop :=
  ∀ a b, l a ≠ 0 → ⟪V b,u a⟫_ℂ ≠ 0 → 0 < m b

theorem measured_support (Q : OrthonormalBasis I ℂ E) {u : A → E}
    {V : OrthonormalBasis B ℂ E} {l : A → ℝ} {m : B → ℝ} (hm : ∀ b, 0 ≤ m b)
    (hs : Supported u V l m) (i : I) (hi : born Q u l i ≠ 0) :
    0 < born Q V m i := by
  apply lt_of_le_of_ne (born_nonneg Q V hm i)
  intro he
  have h0 := (sum_eq_zero_iff_of_nonneg (s := (univ : Finset B))
    (fun b _ => mul_nonneg (hm b) (sq_nonneg ‖⟪Q i,V b⟫_ℂ‖))).mp he.symm
  apply hi
  unfold born
  apply sum_eq_zero
  intro a _
  by_cases ha : l a = 0
  · rw [ha, zero_mul]
  have hz : ⟪Q i,u a⟫_ℂ = 0 := by
    rw [← V.sum_inner_mul_inner]
    apply sum_eq_zero
    intro b hb
    by_cases h : ⟪V b,u a⟫_ℂ = 0
    · rw [h, mul_zero]
    have h1 := (mul_eq_zero.mp (h0 b hb)).resolve_left (hs a b ha h).ne'
    have h2 : ⟪Q i,V b⟫_ℂ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    rw [h2, zero_mul]
  simp [hz]

/-- Classical relative entropy in nats on the positive support. -/
def classicalD (p q : I → ℝ) : ℝ :=
  ∑ i, p i * (Real.log (p i) - Real.log (q i))

/-- Spectral form of Tr ρ(log ρ - log σ) in nats. -/
def quantumD (u : A → E) (V : OrthonormalBasis B ℂ E) (l : A → ℝ) (m : B → ℝ) : ℝ :=
  (∑ a, l a * Real.log (l a)) - ∑ b, born V u l b * Real.log (m b)

private theorem term {x y w : ℝ} (hs : w ≠ 0 → x ≠ 0 ∧ y ≠ 0) :
    -w * Real.log (y/x) = w * (Real.log x - Real.log y) := by
  by_cases hw : w = 0
  · simp [hw]
  rw [Real.log_div (hs hw).2 (hs hw).1]
  ring

theorem measurement_dpi (Q : OrthonormalBasis I ℂ E) {u : A → E}
    (hu : Orthonormal ℂ u) (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hs : Supported u V l m) :
    classicalD (born Q u l) (born Q V m) ≤ quantumD u V l m := by
  have hw : ∀ j : A × B, weights u V l j ≠ 0 → 0 < l j.1 ∧ 0 < m j.2 := by
    rintro ⟨a,b⟩ h
    have h1 : l a ≠ 0 := by
      intro h'
      simp [weights,h'] at h
    have h2 : ⟪V b,u a⟫_ℂ ≠ 0 := by
      intro h'
      simp [weights,h'] at h
    exact ⟨lt_of_le_of_ne (hl a) (Ne.symm h1),hs a b h1 h2⟩
  have hi := measured_support Q hm hs
  have hcmp := log_comparison
    (p := born Q u l) (r := fun i => born Q V m i / born Q u l i)
    (q := weights u V l) (u := fun j => m j.2 / l j.1)
    (fun i => div_nonneg (born_nonneg Q V hm i) (born_nonneg Q u hl i))
    (fun j => div_nonneg (hm _) (hl _))
    (fun i h => div_pos (hi i h) (lt_of_le_of_ne (born_nonneg Q u hl i) (Ne.symm h)))
    (fun j h => div_pos (hw j h).2 (hw j h).1)
    ((born_sum Q hu l).trans (weights_sum hu V l).symm)
    (fun _ ht => resolvent_measurement Q hu V hl hm ht)
  refine le_trans (le_of_eq ?_) (le_trans hcmp (le_of_eq ?_))
  · unfold classicalD
    exact sum_congr rfl fun i _ => (term (fun h => ⟨h,(hi i h).ne'⟩)).symm
  · calc
      _ = ∑ j : A × B, weights u V l j * (Real.log (l j.1) - Real.log (m j.2)) := by
          exact sum_congr rfl fun j _ => term (fun h => ⟨(hw j h).1.ne', (hw j h).2.ne'⟩)
      _ = quantumD u V l m := by
          simp only [quantumD, Fintype.sum_prod_type, weights, mul_sub, sum_sub_distrib]
          congr 1
          · simp only [← sum_mul, ← mul_sum, V.sum_sq_norm_inner, hu.1, one_pow, mul_one]
          · rw [sum_comm]
            simp only [born, sum_mul]

end CQC.Entropy
