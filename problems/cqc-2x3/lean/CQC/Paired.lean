import CQC.Fisher

/-! The two simultaneous variational tests for the large-bias argument.
The angular comparison for the qutrit bases is an explicit hypothesis.
All spectral computations allow zero weights. -/

noncomputable section
namespace CQC.Paired
open Finset Fisher
open scoped InnerProductSpace ComplexConjugate

def d : ℝ := 17/100
def cost : ℝ := 1 + d^2 + (2*d/3)*(1+6/19)

theorem cost_pos : 0 < cost := by norm_num [cost,d]

def kernel (a b : ℝ) := ((a+b)/2+2*Real.sqrt a*Real.sqrt b)/3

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

theorem log_le_kernel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logMean a b ≤ kernel a b := by
  by_cases hz : a = 0 ∨ b = 0
  · rw [logMean, if_pos hz]
    unfold kernel
    positivity
  have h₁ := ha.lt_of_ne (Ne.symm (not_or.mp hz).1)
  have h₂ := hb.lt_of_ne (Ne.symm (not_or.mp hz).2)
  by_cases hne : a = b
  · subst b
    rw [logMean, if_neg hz, if_pos rfl]
    unfold kernel
    linarith only [Real.mul_self_sqrt ha]
  have hu := Real.sqrt_pos.2 h₁
  have hv := Real.sqrt_pos.2 h₂
  have h : Real.sqrt a ≠ Real.sqrt b := by
    intro e
    apply hne
    calc
      a = (Real.sqrt a)^2 := (Real.sq_sqrt ha).symm
      _ = (Real.sqrt b)^2 := by rw [e]
      _ = b := Real.sq_sqrt hb
  have hx := log_sq hu hv h
  rw [Real.sq_sqrt ha,Real.sq_sqrt hb] at hx
  rw [hx]
  unfold kernel
  linarith only [logMean_deficit hu.le hv.le, Real.sq_sqrt ha,Real.sq_sqrt hb]

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

def mix (A B : ι → ι → ℂ) (i j : ι) : ℂ := A i j - (d:ℂ)*B i j

def cov (p : ι → ℝ) (A B : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, kernel (p i) (p j)*(conj (A i j)*B i j).re

theorem mix_paired (N A B : ι → ι → ℂ) :
    paired N (mix A B) = paired N A - d*paired N B ∧
    paired (mix A B) N = paired A N - d*paired B N := by
  constructor
  all_goals
    simp only [paired,mix,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    ring

theorem form_le_cov {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (A : ι → ι → ℂ) :
    form p A ≤ cov p A A := by
  unfold form cov
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have he : (conj (A i j)*A i j).re = ‖A i j‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,
      Complex.conj_im]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (log_le_kernel (hp i) (hp j)) (sq_nonneg _)

theorem mix_cov (p : ι → ℝ) (A B : ι → ι → ℂ) :
    cov p (mix A B) (mix A B) + cov p (mix B A) (mix B A) =
    (1+d^2)*(cov p A A+cov p B B)-4*d*cov p A B := by
  simp only [cov,mix,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- Here I is the sum of the two skew informations, v the sum of
the two classical variances. The angular inequality is used after
changing the sign of the second diagonal observable. -/
theorem from_angle {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (A B : ι → ι → ℂ)
    {I v : ℝ} (hi : 0 ≤ I)
    (hv : cov p A A+cov p B B = v-2/3*I)
    (ha : -6*cov p A B ≤ (1+6/19)*v + (19/3-6/19)*I) :
    form p (mix A B) + form p (mix B A) ≤ cost*v := by
  refine (add_le_add (form_le_cov hp _) (form_le_cov hp _)).trans ?_
  rw [mix_cov,hv]
  unfold cost d
  linarith only [ha,hi]

def Angular (p : ι → ℝ) (Q : α → ι → ℂ) (R : β → ι → ℂ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ), Centered p Q f → Centered p R g →
  let A := observable Q f
  let B := observable R g
  let v := charge p Q f + charge p R g
  ∃ I : ℝ, 0 ≤ I ∧ cov p A A+cov p B B = v-2/3*I ∧
     -6*cov p A B ≤ (1+6/19)*v + (19/3-6/19)*I

omit [Fintype ι] in
private theorem mix_ok {p : ι → ℝ} {M N : ι → ι → ℂ}
    (hM : Supported p M) (hN : Supported p N) :
    Supported p (mix M N) :=
  fun i j h => by simp [mix,hM i j h,hN i j h]

private theorem zero_total {M N : ι → ι → ℂ}
    (hM : ∑ i, (M i i).re = 0) (hN : ∑ i, (N i i).re = 0) :
    ∑ i, (mix M N i i).re = 0 := by
  simp [mix,Complex.mul_re,sum_sub_distrib,← mul_sum,hM,hN]

theorem metric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : OrthonormalBasis ι ℂ E) (Q : OrthonormalBasis α ℂ E)
    (R : OrthonormalBasis β ℂ E) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : Angular p (coords U Q) (coords U R))
    {Z X : ι → ι → ℂ} (hZ : Supported p Z) (hX : Supported p X)
    (hz : ∑ i, (Z i i).re = 0) (hx : ∑ i, (X i i).re = 0) :
    variance p (mix Z X) (coords U Q) / cost +
      variance p (mix X Z) (coords U R) / cost ≤ energy p Z + energy p X := by
  obtain ⟨f,hf,h₁⟩ := score hp (mix_ok hZ hX) (coords U Q)
    ((total U Q _).trans (zero_total hz hx)) cost cost_pos
  obtain ⟨g,hg,h₂⟩ := score hp (mix_ok hX hZ) (coords U R)
    ((total U R _).trans (zero_total hx hz)) cost cost_pos
  let A := observable (coords U Q) f
  let B := observable (coords U R) g
  obtain ⟨I,hi,hv,ha⟩ := h f g hf hg
  have hk := from_angle hp A B hi hv ha
  have hl := dual hp hZ (mix A B)
  have hr := dual hp hX (mix B A)
  rw [(mix_paired Z A B).1] at hl
  rw [(mix_paired X B A).1] at hr
  rw [(mix_paired A Z X).2] at h₁
  rw [(mix_paired B X Z).2] at h₂
  dsimp only [A,B] at hl hr hk
  linarith only [h₁,h₂,hl,hr,hk]

end CQC.Paired
