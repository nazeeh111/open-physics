import CQC.Fisher

/-! The two qutrit readout estimates have different quadratic penalties.
This file isolates the dependence on that parameter. The polynomial
certificates and the analytic entropy input are outside this module. -/
noncomputable section
namespace CQC.Fisher
open Finset
open scoped InnerProductSpace Classical

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def WeightedCertificate (p : ι → ℝ) (R : α → ι → ℂ) (Q : β → ι → ℂ)
    (c : ℝ) : Prop :=
  ∀ (a : α → ℝ) (b : β → ℝ), Centered p R a → Centered p Q b →
  let H := observable R a + observable Q b
  ∃ K, arithmetic p H - trial p H K ≤ charge p R a + c * charge p Q b

theorem weighted_metric (U : OrthonormalBasis ι ℂ E) (R : OrthonormalBasis α ℂ E)
    (Q : OrthonormalBasis β ℂ E) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {c : ℝ} (hc : 0 < c) (h : WeightedCertificate p (coords U R) (coords U Q) c)
    {N : ι → ι → ℂ} (hs : Supported p N) (ht : ∑ i, (N i i).re = 0) :
    variance p N (coords U R) + variance p N (coords U Q) / c ≤ energy p N := by
  obtain ⟨a,ha,h₁⟩ := score hp hs (coords U R) ((total U R N).trans ht) 1 one_pos
  obtain ⟨b,hb,h₂⟩ := score hp hs (coords U Q) ((total U Q N).trans ht) c hc
  let H := observable (coords U R) a + observable (coords U Q) b
  obtain ⟨K,hh⟩ := h a b ha hb
  have hadd : paired N H =
      paired N (observable (coords U R) a) + paired N (observable (coords U Q) b) := by
    simp only [H, paired, Pi.add_apply, mul_add, Complex.add_re, sum_add_distrib]
  have hl := dual hp hs H
  rw [hadd] at hl
  rw [one_mul, div_one] at h₁
  rw [← h₂, ← h₁]
  linarith only [hl, trial_bound hp H K, hh]

/-- With penalty 467/100 on the second readout, the net gain is
31/467000 times its variance. No positivity of an individual mass is used. -/
theorem large_outcome_gain (U : OrthonormalBasis ι ℂ E)
    (R : OrthonormalBasis α ℂ E) (Q : OrthonormalBasis β ℂ E)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : WeightedCertificate p (coords U R) (coords U Q) (467/100))
    {N : ι → ι → ℂ} (hs : Supported p N) (ht : ∑ i, (N i i).re = 0)
    {G : ℝ} (hg : energy p N - variance p N (coords U R) -
      107/500 * variance p N (coords U Q) ≤ 2 * G) :
    31/467000 * variance p N (coords U Q) ≤ G := by
  have hc : (0 : ℝ) < 467/100 := by norm_num
  linarith only [weighted_metric U R Q hp hc h hs ht, hg]

theorem variance_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (N : ι → ι → ℂ) (Q : α → ι → ℂ) : 0 ≤ variance p N Q := by
  refine sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) ?_
  exact sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

/-- The zero-variance alternative is valid even at unused outcomes.
Supportedness is essential when the denominator is zero. -/
theorem zero_variance_iff {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {N : ι → ι → ℂ} (hs : Supported p N) (Q : α → ι → ℂ) :
    variance p N Q = 0 ↔ ∀ i, paired N (ray (Q i)) = 0 := by
  constructor
  · intro h i
    by_cases he : mass p (Q i) = 0
    · exact empty hp hs _ he
    have n (l : α) (_ : l ∈ (univ : Finset α)) :
        0 ≤ paired N (ray (Q l)) ^ 2 / mass p (Q l) :=
      div_nonneg (sq_nonneg _) (sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _))
    have hz := (sum_eq_zero_iff_of_nonneg n).mp h i (mem_univ _)
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hz).resolve_right he)
  · intro h
    simp [variance, h]

end CQC.Fisher
