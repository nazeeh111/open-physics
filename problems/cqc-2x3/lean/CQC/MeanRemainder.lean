import CQC.Fisher

/-! The spectral remainder and its variational consequence. The
positive matrix comparison in Weyl coordinates is a separate hypothesis.
A zero eigenvalue is allowed and forces the corresponding entries of the
tangent to vanish by Supported. -/

noncomputable section
namespace CQC.MeanRemainder
open Finset Fisher
open scoped InnerProductSpace ComplexConjugate

def mid (a b : ℝ) := (5*((a+b)/2)+3*Real.sqrt a*Real.sqrt b)/8

private theorem log_sq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hd : s ≠ t) :
    logMean (s^2) (t^2) = ((s+t)/2) * logMean s t := by
  have h : s^2 ≠ t^2 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact hd h
    · linarith
  simp only [logMean, if_neg (not_or.mpr ⟨hs.ne', ht.ne'⟩),
    if_neg (not_or.mpr ⟨pow_ne_zero 2 hs.ne', pow_ne_zero 2 ht.ne'⟩),
    if_neg hd, if_neg h, Real.log_pow, Nat.cast_ofNat]
  rw [show 2*Real.log s-2*Real.log t = 2*(Real.log s-Real.log t) by ring,
    div_mul_eq_div_div]
  ring

theorem mid_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < mid a b := by
  unfold mid
  positivity

private theorem separation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    7*((a+b)/2 - Real.sqrt a*Real.sqrt b) ≤ 24*(mid a b - logMean a b) := by
  have hu := Real.sqrt_pos.2 ha
  have hv := Real.sqrt_pos.2 hb
  have h : Real.sqrt a ≠ Real.sqrt b := by
    intro e
    apply hne
    calc
      a = (Real.sqrt a)^2 := (Real.sq_sqrt ha.le).symm
      _ = (Real.sqrt b)^2 := by rw [e]
      _ = b := Real.sq_sqrt hb.le
  have hx := log_sq hu hv h
  rw [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] at hx
  rw [hx]
  unfold mid
  linarith only [logMean_deficit hu.le hv.le, Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]

theorem inverse_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : a ≠ b → a+b ≤ 1) :
    1 / mid a b + 7/24 * (a-b)^2 ≤ 1 / logMean a b := by
  by_cases h : a = b
  · subst b
    have hs := Real.mul_self_sqrt ha.le
    have hm : mid a a = a := by unfold mid; linarith
    rw [hm, sub_self, logMean, if_neg (not_or.mpr ⟨ha.ne',ha.ne'⟩), if_pos rfl]
    simp
  have hm := mid_pos ha hb
  have hl := logMean_pos ha hb
  have hd := separation ha hb h
  have hp : 0 ≤ (a+b)/2 - Real.sqrt a*Real.sqrt b := by
    linarith only [sq_nonneg (Real.sqrt a - Real.sqrt b),
      Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  have m : mid a b ≤ 1/2 := by unfold mid; linarith only [hp,ht h]
  have l : logMean a b ≤ 1/2 := by linarith only [hp, hd, m]
  have hu : (a-b)^2 ≤ 4*((a+b)/2 - Real.sqrt a*Real.sqrt b) := by
    calc
      _ = 4*((a+b)/2 - Real.sqrt a*Real.sqrt b)*
          ((a+b)/2 + Real.sqrt a*Real.sqrt b) := by
        rw [mul_assoc, mul_comm (_ - _) (_ + _), ← sq_sub_sq]
        rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith only [hp,ht h])
  have hj : (a-b)^2 * mid a b * logMean a b ≤ (a-b)^2 / 4 := by
    calc
      _ ≤ (a-b)^2 * (1/2) * (1/2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left m (sq_nonneg _)) l hl.le (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hm
  rw [add_mul, div_mul_cancel₀ _ hm.ne', div_mul_eq_mul_div]
  apply le_of_mul_le_mul_right _ hl
  rw [mul_right_comm (1 / logMean a b) (mid a b) (logMean a b), div_mul_cancel₀ _ hl.ne']
  linarith only [hd,hu,hj]

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

def formM (p : ι → ℝ) (H : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, mid (p i) (p j) * ‖H i j‖^2

def defect (p : ι → ℝ) (N : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, (p i-p j)^2 * ‖N i j‖^2

private theorem entry {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a ≠ b → a+b ≤ 1)
    (n h : ℂ) (hs : a = 0 ∨ b = 0 → n = 0) :
    2*(conj n*h).re + 7/24*((a-b)^2*‖n‖^2) ≤ ‖n‖^2 / logMean a b + mid a b*‖h‖^2 := by
  by_cases he : a = 0 ∨ b = 0
  · have hp : 0 ≤ mid a b := by unfold mid; positivity
    simpa [hs he] using mul_nonneg hp (sq_nonneg ‖h‖)
  have ha' := ha.lt_of_ne (Ne.symm (not_or.mp he).1)
  have hb' := hb.lt_of_ne (Ne.symm (not_or.mp he).2)
  have hm := mid_pos ha' hb'
  have bound : 2*(conj n*h).re ≤ ‖n‖^2 / mid a b + mid a b*‖h‖^2 := by
    apply le_of_mul_le_mul_right _ hm
    rw [add_mul, div_mul_cancel₀ _ hm.ne']
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linarith only [sq_nonneg (n.re-mid a b*h.re),sq_nonneg (n.im-mid a b*h.im)]
  have hl := mul_le_mul_of_nonneg_right (inverse_gap ha' hb' ht) (sq_nonneg ‖n‖)
  rw [add_mul, one_div, one_div] at hl
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [hl,bound]

theorem dual_bound (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i j, p i ≠ p j → p i+p j ≤ 1)
    {N : ι → ι → ℂ} (hs : Supported p N) (H : ι → ι → ℂ) :
    2*paired N H + 7/24 * defect p N ≤ energy p N + formM p H := by
  simp only [paired,defect,energy,formM,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    entry (hp i) (hp j) (ht i j) _ _ (hs i j)

def Certificate (p : ι → ℝ) (Q : α → ι → ℂ) (R : β → ι → ℂ) (d e : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ), Centered p Q f → Centered p R g →
    formM p (observable Q f + observable R g) ≤ d*charge p Q f + e*charge p R g

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem metric (U : OrthonormalBasis ι ℂ E) (Q : OrthonormalBasis α ℂ E)
    (R : OrthonormalBasis β ℂ E) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i j, p i ≠ p j → p i+p j ≤ 1)
    {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (hc : Certificate p (coords U Q) (coords U R) d e)
    {N : ι → ι → ℂ} (hs : Supported p N) (hn : ∑ i, (N i i).re = 0) :
    variance p N (coords U Q) / d + variance p N (coords U R) / e +
      7/24 * defect p N ≤ energy p N := by
  obtain ⟨f,hf,h₁⟩ := score hp hs (coords U Q) ((total U Q N).trans hn) d hd
  obtain ⟨g,hg,h₂⟩ := score hp hs (coords U R) ((total U R N).trans hn) e he
  have h := dual_bound p hp ht hs (observable (coords U Q) f + observable (coords U R) g)
  simp only [paired,Pi.add_apply,mul_add,Complex.add_re,sum_add_distrib] at h
  unfold paired at h₁ h₂
  linarith only [h,h₁,h₂,hc f g hf hg]

end CQC.MeanRemainder
