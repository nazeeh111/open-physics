import CQC.Measurement

/-! Logarithmic mean and variational estimates for the uniform qutrit
readout argument. The finite positive matrix certificates are separate. -/

noncomputable section
namespace CQC.Fisher
open Set Finset
open scoped ComplexConjugate

def logMean (a b : ℝ) : ℝ :=
  if a = 0 ∨ b = 0 then 0
  else if a = b then a else (a-b) / (Real.log a - Real.log b)

theorem logMean_comm (a b : ℝ) : logMean a b = logMean b a := by
  by_cases h : a = b
  · rw [h]
  simp only [logMean, if_neg h, if_neg (Ne.symm h), or_comm]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

theorem logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < logMean a b := by
  unfold logMean
  rw [if_neg (not_or.mpr ⟨ha.ne',hb.ne'⟩)]
  rcases lt_trichotomy a b with h|h|h
  · rw [if_neg h.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log ha h))
  · rw [if_pos h]
    exact ha
  rw [if_neg h.ne']
  exact div_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log hb h))

private theorem rational_log {a b : ℝ} (ha : 0 < a) (h : a < b) :
    3*(b^2-a^2) / (b^2+4*b*a+a^2) < Real.log b - Real.log a := by
  let f := fun t : ℝ => Real.log t - 3*(t^2-a^2) / (t^2+4*t*a+a^2)
  let g := fun t : ℝ => (t-a)^4/(t*(t^2+4*t*a+a^2)^2)
  have hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t := by
    intro t ht
    have ht0 := ha.trans_le ht.1
    have hi := hasDerivAt_id' t
    have hq : 0 < t^2+4*t*a+a^2 := by positivity
    convert (hi.log ht0.ne').sub ((((hi.pow 2).sub_const (a^2)).const_mul
      (3:ℝ)).div (((hi.pow 2).add ((hi.const_mul 4).mul_const a)).add_const (a^2))
        hq.ne') using 1
    dsimp [g]
    field_simp
    ring
  have hp : ∀ t ∈ Ioo a b, 0 < g t := by
    intro t ht
    have ht0 := ha.trans ht.1
    have hx := sub_pos.mpr ht.1
    unfold g
    positivity
  have hh := incOn h hd hp
  dsimp [f] at hh
  rw [sub_self, mul_zero, zero_div, sub_zero] at hh
  linarith

private theorem lower_pair {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    (b-a)^2 ≤ 6*(a+b)*((a+b)/2 - logMean a b) := by
  rcases ha.eq_or_lt with e|e
  · subst a
    simp only [logMean, true_or, if_true, add_zero, zero_add, sub_zero]
    nlinarith [sq_nonneg b]
  rcases h.eq_or_lt with eq|eq
  · subst b
    rw [logMean, if_neg (not_or.mpr ⟨e.ne',e.ne'⟩), if_pos rfl]
    linarith
  have hb := e.trans eq
  have hp := sub_pos.mpr (Real.log_lt_log e eq)
  have hu := rational_log e eq
  rw [div_lt_iff₀ (show 0 < b^2+4*b*a+a^2 by positivity)] at hu
  rw [logMean_comm, logMean, if_neg (not_or.mpr ⟨hb.ne',e.ne'⟩), if_neg eq.ne']
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc (6*(a+b)), sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [hu]

/-- This version needs no division by a possibly vanishing sum. -/
theorem logMean_deficit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)^2 ≤ 6*(a+b)*((a+b)/2 - logMean a b) := by
  rcases le_total a b with h|h
  · rw [sub_sq_comm]
    exact lower_pair ha h
  rw [logMean_comm, add_comm a b]
  exact lower_pair hb h

/-- A trial commutator entry, in a spectral basis. -/
theorem entry_deficit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z w : ℂ) :
    logMean a b * ‖z‖^2 +
      (2*(a-b)*(conj w*z).re - (a+b)*‖w‖^2)/6 ≤ (a+b)*‖z‖^2/2 := by
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · have h : a = 0 := by linarith
    have g : b = 0 := by linarith
    simp [h,g,logMean]
  apply le_of_mul_le_mul_right _ e
  have h := mul_le_mul_of_nonneg_right (logMean_deficit ha hb) (sq_nonneg ‖z‖)
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  linarith only [h, sq_nonneg ((a-b)*z.re - (a+b)*w.re),
    sq_nonneg ((a-b)*z.im - (a+b)*w.im)]

variable {ι : Type*} [Fintype ι]

def form (p : ι → ℝ) (H : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, logMean (p i) (p j) * ‖H i j‖^2

def arithmetic (p : ι → ℝ) (H : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, (p i+p j)*‖H i j‖^2/2

def trial (p : ι → ℝ) (H K : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, (2*(p i-p j)*(conj (K i j)*H i j).re - (p i+p j)*‖K i j‖^2)/6

theorem trial_bound {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (H K : ι → ι → ℂ) :
    form p H + trial p H K ≤ arithmetic p H := by
  simp only [form, trial, arithmetic, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => entry_deficit (hp i) (hp j) _ _

def energy (p : ι → ℝ) (N : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, ‖N i j‖^2 / logMean (p i) (p j)

def paired (N H : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, (conj (N i j) * H i j).re

def Supported (p : ι → ℝ) (N : ι → ι → ℂ) : Prop :=
  ∀ i j, p i = 0 ∨ p j = 0 → N i j = 0

private theorem entry_dual {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℂ} (h : ℂ)
    (hs : a = 0 ∨ b = 0 → n = 0) :
    2 * (conj n * h).re ≤ ‖n‖^2 / logMean a b + logMean a b * ‖h‖^2 := by
  by_cases he : a = 0 ∨ b = 0
  · simp [hs he,logMean,he]
  have hm := logMean_pos (ha.lt_of_ne (Ne.symm (not_or.mp he).1))
    (hb.lt_of_ne (Ne.symm (not_or.mp he).2))
  apply le_of_mul_le_mul_right _ hm
  rw [add_mul, div_mul_cancel₀ _ hm.ne']
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  linarith only [sq_nonneg (n.re - logMean a b*h.re),
    sq_nonneg (n.im - logMean a b*h.im)]

theorem dual {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {N : ι → ι → ℂ} (hs : Supported p N) (H : ι → ι → ℂ) :
    2 * paired N H ≤ energy p N + form p H := by
  simp only [paired, energy, form, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => entry_dual (hp i) (hp j) _ (hs i j)

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Coordinates of one projection in the eigenbasis. -/
def ray (v : ι → ℂ) (i j : ι) : ℂ := v i * conj (v j)

def mass (p : ι → ℝ) (v : ι → ℂ) : ℝ := ∑ i, p i * ‖v i‖^2

def observable (Q : α → ι → ℂ) (a : α → ℝ) (i j : ι) : ℂ :=
  ∑ l, (a l : ℂ) * ray (Q l) i j

def variance (p : ι → ℝ) (N : ι → ι → ℂ) (Q : α → ι → ℂ) : ℝ :=
  ∑ l, (paired N (ray (Q l)))^2 / mass p (Q l)

def charge (p : ι → ℝ) (Q : α → ι → ℂ) (a : α → ℝ) : ℝ :=
  ∑ l, mass p (Q l) * (a l)^2

def Centered (p : ι → ℝ) (Q : α → ι → ℂ) (a : α → ℝ) : Prop :=
  ∑ l, mass p (Q l) * a l = 0

theorem empty {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {N : ι → ι → ℂ}
    (hs : Supported p N) (v : ι → ℂ) (h : mass p v = 0) :
    paired N (ray v) = 0 := by
  have e := (sum_eq_zero_iff_of_nonneg (s := (univ : Finset ι))
    (fun i _ => mul_nonneg (hp i) (sq_nonneg ‖v i‖))).mp h
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hi : p i = 0
  · simp [hs i j (Or.inl hi)]
  have hzero := norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (e i (mem_univ _))).resolve_left hi))
  simp [ray,hzero]

theorem readout (Q : α → ι → ℂ) (a : α → ℝ) (N : ι → ι → ℂ) :
    paired N (observable Q a) = ∑ l, a l * paired N (ray (Q l)) := by
  simp only [paired,observable,mul_sum,Complex.re_sum]
  rw [sum_comm (f := fun l i => ∑ j, a l * (conj (N i j) * ray (Q l) i j).re)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by
    rw [mul_left_comm]
    simp

theorem score {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {N : ι → ι → ℂ} (hs : Supported p N) (Q : α → ι → ℂ)
    (ht : ∑ l, paired N (ray (Q l)) = 0) (c : ℝ) (hc : 0 < c) :
    ∃ a : α → ℝ, Centered p Q a ∧
      2 * paired N (observable Q a) - c * charge p Q a = variance p N Q / c := by
  let a := fun l => paired N (ray (Q l)) / (c * mass p (Q l))
  refine ⟨a,?_,?_⟩
  · unfold Centered
    calc
      _ = (∑ l, paired N (ray (Q l))) / c := by
        rw [sum_div]
        refine sum_congr rfl fun l _ => ?_
        by_cases h : mass p (Q l) = 0
        · simp [h, empty hp hs _ h]
        dsimp [a]
        field_simp
        ring
      _ = _ := by rw [ht,zero_div]
  rw [readout]
  simp only [charge,variance,mul_sum,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : mass p (Q l) = 0
  · simp [a,h]
  dsimp [a]
  field_simp
  ring

open scoped InnerProductSpace Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def coords (U : OrthonormalBasis ι ℂ E) (Q : OrthonormalBasis α ℂ E) :
    α → ι → ℂ := fun l i => ⟪U i,Q l⟫_ℂ

theorem mass_born (U : OrthonormalBasis ι ℂ E) (Q : OrthonormalBasis α ℂ E)
    (p : ι → ℝ) (l : α) :
    mass p (coords U Q l) = Entropy.born Q U p l := by
  unfold mass coords Entropy.born
  exact sum_congr rfl fun i _ => by rw [← inner_conj_symm (U i) (Q l),RCLike.norm_conj]

theorem total (U : OrthonormalBasis ι ℂ E) (Q : OrthonormalBasis α ℂ E)
    (N : ι → ι → ℂ) :
    ∑ l, paired N (ray (coords U Q l)) = ∑ i, (N i i).re := by
  unfold paired ray coords
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Complex.re_sum, ← mul_sum, inner_conj_symm, Q.sum_inner_mul_inner]
  have h : ∀ j, ⟪U i,U j⟫_ℂ = if i = j then 1 else 0 :=
    fun j => (orthonormal_iff_ite.mp U.orthonormal) i j
  simp [h]

/-- The certificate assumption is a quadratic inequality on centered
diagonal observables. In this order the second observation is penalized. -/
def Certificate (p : ι → ℝ) (R : α → ι → ℂ) (Q : β → ι → ℂ) : Prop :=
  ∀ (a : α → ℝ) (b : β → ℝ), Centered p R a → Centered p Q b →
  let H := observable R a + observable Q b
  ∃ K, arithmetic p H - trial p H K ≤ charge p R a + 23/5 * charge p Q b

theorem metric (U : OrthonormalBasis ι ℂ E) (R : OrthonormalBasis α ℂ E)
    (Q : OrthonormalBasis β ℂ E) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : Certificate p (coords U R) (coords U Q))
    {N : ι → ι → ℂ} (hs : Supported p N) (ht : ∑ i, (N i i).re = 0) :
    variance p N (coords U R) + 5/23 * variance p N (coords U Q) ≤ energy p N := by
  obtain ⟨a,ha,h₁⟩ := score hp hs (coords U R) ((total U R N).trans ht) 1 one_pos
  obtain ⟨b,hb,h₂⟩ := score hp hs (coords U Q) ((total U Q N).trans ht)
    (23/5) (by norm_num)
  let H := observable (coords U R) a + observable (coords U Q) b
  obtain ⟨K,hh⟩ := h a b ha hb
  have hadd : paired N H =
      paired N (observable (coords U R) a) + paired N (observable (coords U Q) b) := by
    simp only [H, paired, Pi.add_apply, mul_add, Complex.add_re, sum_add_distrib]
  have hl := dual hp hs H
  rw [hadd] at hl
  linarith only [hl,trial_bound hp H K,hh,h₁,h₂]

/-- The last step in nats, given the crossed estimate and the uniform
tangent bound in the paper. -/
theorem gap (U : OrthonormalBasis ι ℂ E) (R : OrthonormalBasis α ℂ E)
    (Q : OrthonormalBasis β ℂ E) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (h : Certificate p (coords U R) (coords U Q))
    {N : ι → ι → ℂ} (hs : Supported p N) (ht : ∑ i, (N i i).re = 0)
    {G : ℝ} (hg : energy p N - variance p N (coords U R) -
      107/500 * variance p N (coords U Q) ≤ 2 * G) :
    39/23000 * variance p N (coords U Q) ≤ G := by
  linarith only [metric U R Q hp h hs ht, hg]

end CQC.Fisher
