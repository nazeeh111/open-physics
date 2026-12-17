import CQC.RecoveryKernel

/-! An explicit projective-measurement remainder in the spectral model.
We use arbitrary complete eigenbases and nonnegative, unnormalized spectra. -/

noncomputable section
namespace CQC.Entropy.Recovery

open Finset
open scoped InnerProductSpace ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

theorem tangent_weight {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    {d : I → ℝ} (hd : ∀ i, 0 < d i) (v : I → ℂ)
    (hs : l ≠ 0 → (∑ i, v i) ≠ 0 → 0 < m) :
    (∑ i, ∑ j, (d i * slope (d i) (d j) - Real.log (d i)) *
      (l * pair (v i) (v j))) ≤
      l * ‖∑ i, v i‖^2 * (Real.log l - Real.log m) / 2 +
      ∑ i, ∑ j, slope (d i) (d j) *
        (Real.sqrt l * Real.sqrt m * pair (v i) (v j)) := by
  rcases hl.eq_or_lt with h|h
  · simp [← h]
  let a := Real.sqrt m / Real.sqrt l
  have ha : 0 ≤ a := by unfold a; positivity
  have h0 : a = 0 → (∑ i, v i) = 0 := by
    intro e
    by_contra hne
    have hm' := hs h.ne' hne
    exact (ne_of_gt (show 0 < a by unfold a; positivity)) e
  have ht := mul_nonneg h.le (tangent ha hd v h0)
  have hm0 : l * a = Real.sqrt l * Real.sqrt m := by
    unfold a
    rw [← mul_div_assoc, div_eq_iff (ne_of_gt (Real.sqrt_pos.2 h))]
    nlinarith only [congrArg (fun x => x * Real.sqrt m) (Real.sq_sqrt h.le)]
  have ha0 : l * ‖∑ i, v i‖^2 * (Real.log l - Real.log m) / 2 =
      -l * Real.log a * (∑ i, ∑ j, pair (v i) (v j)) := by
    rw [pair_sum]
    by_cases hv : (∑ i, v i) = 0
    · simp [hv]
    have hm' := hs h.ne' hv
    unfold a
    rw [Real.log_div (Real.sqrt_pos.2 hm').ne' (Real.sqrt_pos.2 h).ne',
      Real.log_sqrt hm, Real.log_sqrt h.le]
    ring
  rw [ha0, ← sub_nonneg]
  refine le_trans ht (le_of_eq ?_)
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← hm0]
  ring

def entry (U : OrthonormalBasis A ℂ E) (l : A → ℝ) (x y : E) : ℂ :=
  ∑ a, (l a : ℂ) * (⟪x,U a⟫_ℂ * ⟪U a,y⟫_ℂ)

def atom (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E) (i : I) (a : A) (b : B) : ℂ :=
  ⟪V b,Q i⟫_ℂ * ⟪Q i,U a⟫_ℂ

theorem entry_self (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (l : A → ℝ) (i : I) :
    entry U l (Q i) (Q i) = (born Q U l i : ℂ) := by
  simp only [entry, born, Complex.ofReal_sum, Complex.ofReal_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← inner_conj_symm (U a) (Q i), mul_comm _ (conj _), Complex.conj_mul']
  norm_cast

theorem spectral_pair (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E) (l : A → ℝ) (m : B → ℝ) (i j : I) :
    (∑ a, ∑ b, l a * m b * pair (atom Q U V i a b) (atom Q U V j a b)) =
      pair (entry U l (Q i) (Q j)) (entry V m (Q i) (Q j)) := by
  simp only [pair, entry, atom, map_sum, map_mul, Complex.conj_ofReal, inner_conj_symm,
    sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have h (t : ℝ) (z : ℂ) : t * z.re = ((t:ℂ) * z).re := by simp
  rw [h, Complex.ofReal_mul]
  congr 1
  ring

theorem diagonal_pair (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E) (l : A → ℝ) (i j : I) :
    (∑ a, ∑ b, l a * pair (atom Q U V i a b) (atom Q U V j a b)) =
      if i = j then born Q U l i else 0 := by
  have h := spectral_pair Q U V l (fun _ => 1) i j
  simp only [mul_one] at h
  rw [h]
  have hc : entry V (fun _ => 1) (Q i) (Q j) = if i = j then (1:ℂ) else 0 := by
    simpa [entry, V.sum_inner_mul_inner] using (orthonormal_iff_ite.mp Q.orthonormal i j)
  rw [hc]
  split
  · rename_i e
    subst j
    simp [pair,entry_self]
  simp [pair]

theorem four_sums (f : A → B → I → I → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (A × B))) (t := (univ : Finset (I × I)))
      (f := fun ab ij => f ab.1 ab.2 ij.1 ij.2))

theorem spectral_log (U : OrthonormalBasis A ℂ E) (V : OrthonormalBasis B ℂ E)
    (l : A → ℝ) (m : B → ℝ) :
    (∑ a, ∑ b, l a * ‖⟪V b,U a⟫_ℂ‖^2 * (Real.log (l a) - Real.log (m b))/2) =
      quantumD U V l m / 2 := by
  simp only [← sum_div, mul_sub, sum_sub_distrib, quantumD]
  congr 2
  · simp only [← sum_mul, ← mul_sum, V.sum_sq_norm_inner, U.orthonormal.1, one_pow, mul_one]
  · rw [sum_comm]
    simp only [born, sum_mul]

/-- A variational test. The d i are arbitrary positive numbers,
including at outcomes of mass zero. -/
theorem response (Q : OrthonormalBasis I ℂ E) (U : OrthonormalBasis A ℂ E)
    (V : OrthonormalBasis B ℂ E)
    {l : A → ℝ} {m : B → ℝ} (hl : ∀ a, 0 ≤ l a) (hm : ∀ b, 0 ≤ m b)
    (hs : Supported U V l m) {d : I → ℝ} (hd : ∀ i, 0 < d i) :
    (∑ i, (1 - Real.log (d i))*born Q U l i) ≤ quantumD U V l m / 2 +
      ∑ i, ∑ j, slope (d i) (d j) *
        pair (entry U (fun a => Real.sqrt (l a)) (Q i) (Q j))
          (entry V (fun b => Real.sqrt (m b)) (Q i) (Q j)) := by
  have h (a : A) (b : B) := tangent_weight (hl a) (hm b) hd
    (fun i => atom Q U V i a b) (by simpa only [atom, Q.sum_inner_mul_inner] using hs a b)
  have s := sum_le_sum (s := (univ : Finset A)) fun a _ =>
    sum_le_sum (s := (univ : Finset B)) fun b _ => h a b
  simp only [sum_add_distrib] at s
  rw [four_sums, four_sums (fun a b i j => slope (d i) (d j) *
      (Real.sqrt (l a)*Real.sqrt (m b)*pair (atom Q U V i a b) (atom Q U V j a b)))] at s
  refine le_trans (le_of_eq ?_) (le_trans s (le_of_eq ?_))
  · refine sum_congr rfl fun i _ => ?_
    have cp (j : I) (z : ℝ) :
        (∑ a, ∑ b, z * (l a * pair (atom Q U V i a b) (atom Q U V j a b))) =
          z * (if i = j then born Q U l i else 0) := by
      rw [← diagonal_pair Q U V l i j]
      simp only [mul_sum]
    simp only [cp]
    rw [sum_eq_single i]
    · simp [slope_self, (hd i).ne']
    · exact fun j _ hji => by simp [Ne.symm hji]
    · simp
  · congr 1
    · rw [← spectral_log]
      simp only [atom,Q.sum_inner_mul_inner]
    · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [← spectral_pair]
        simp only [mul_sum]

end CQC.Entropy.Recovery
