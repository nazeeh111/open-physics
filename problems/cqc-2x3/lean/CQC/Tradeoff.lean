import CQC.Fisher

/-! Weighted comparison for two measurement channels. The spectral form takes
the finite covariance certificate as a hypothesis. Its rational Gram identities
and the Weyl coordinate identification are checked separately. -/

noncomputable section
namespace CQC.Tradeoff
open Finset Fisher
open scoped InnerProductSpace

theorem logMean_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    logMean (s^2) (t^2) = ((s+t)/2) * logMean s t := by
  rcases hs.eq_or_lt with h|h
  · subst s
    simp [logMean]
  rcases ht.eq_or_lt with k|k
  · subst t
    simp [logMean]
  by_cases e : s = t
  · subst s
    simp [logMean,k.ne']
    ring
  have ne : s^2 ≠ t^2 := by
    intro he
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp he) with h1|h1
    · exact e h1
    · linarith
  simp only [logMean,if_neg (not_or.mpr ⟨pow_ne_zero 2 h.ne',pow_ne_zero 2 k.ne'⟩),
    if_neg (not_or.mpr ⟨h.ne',k.ne'⟩),if_neg ne,if_neg e,Real.log_pow,Nat.cast_ofNat]
  rw [show 2*Real.log s-2*Real.log t=2*(Real.log s-Real.log t) by ring]
  rw [div_mul_eq_div_div]
  ring

theorem logMean_simpson {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3 * logMean a b ≤ (a+b)/2 + 2 * Real.sqrt a * Real.sqrt b := by
  have hs := Real.sqrt_nonneg a
  have ht := Real.sqrt_nonneg b
  have he := logMean_sq hs ht
  rw [Real.sq_sqrt ha, Real.sq_sqrt hb] at he
  rw [he]
  linarith only [logMean_deficit hs ht, Real.sq_sqrt ha, Real.sq_sqrt hb]

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

def midpoint (p : ι → ℝ) (H : ι → ι → ℂ) : ℝ :=
  ∑ i, ∑ j, Real.sqrt (p i) * Real.sqrt (p j) * ‖H i j‖^2

theorem simpson {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (H : ι → ι → ℂ) :
    3 * form p H ≤ arithmetic p H + 2 * midpoint p H := by
  simp only [form,arithmetic,midpoint,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (logMean_simpson (hp i) (hp j)) (sq_nonneg ‖H i j‖)]

/-- Two quadratic inequalities obtained from the positive forms in the
finite certificate. The second tests the negative of the first observable.
The first uses the coefficient t for its scaling, also allowing t < 0. -/
def Split (p : ι → ℝ) (Q : α → ι → ℂ) (R : β → ι → ℂ) : Prop :=
  ∀ (a : α → ℝ) (b : β → ℝ), Centered p Q a → Centered p R b →
    let H := observable Q a + observable R b
    let V := charge p Q a
    let W := charge p R b
    ∃ f : ℝ, (∀ t : ℝ, 0 ≤ t^2*V+3*W+2*t*f) ∧
      arithmetic p H + 2 * midpoint p H ≤ 3*(V+W)+2*f

theorem from_forms {V W I J c m f h A : ℝ}
    (hx : f+h = c+2*m) (h₁ : ∀ t : ℝ, 0 ≤ t^2*V+3*W+2*t*f)
    (h₂ : 0 ≤ 2*I+2*J-2*h)
    (h₃ : A = 3*(V+W)-2*I-2*J+2*(c+2*m)) :
    ∃ g : ℝ, (∀ t : ℝ, 0 ≤ t^2*V+3*W+2*t*g) ∧ A ≤ 3*(V+W)+2*g :=
  ⟨f,h₁,by linarith⟩

theorem split_bound {V W f d e A : ℝ}
    (hw : 0 ≤ W) (hd : 1 < d) (hde : 1 ≤ 3*(d-1)*(e-1))
    (hs : ∀ t : ℝ, 0 ≤ t^2*V+3*W+2*t*f)
    (ha : 3*A ≤ 3*(V+W)+2*f) : A ≤ d*V+e*W := by
  apply le_of_mul_le_mul_left _ (show 9*(d-1)>0 by linarith)
  linarith only [hs (-(3*(d-1))), mul_le_mul_of_nonneg_right hde hw,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ 3*(d-1) by linarith)]

theorem bound {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {Q : α → ι → ℂ} {R : β → ι → ℂ} (hs : Split p Q R)
    {d e : ℝ} (hd : 1 < d) (hde : 1 ≤ 3*(d-1)*(e-1))
    (a : α → ℝ) (b : β → ℝ) (ha : Centered p Q a) (hb : Centered p R b) :
    form p (observable Q a + observable R b) ≤
      d * charge p Q a + e * charge p R b := by
  have hw : 0 ≤ charge p R b := sum_nonneg fun j _ =>
    mul_nonneg (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨f,hf,hv⟩ := hs a b ha hb
  exact split_bound hw hd hde hf ((simpson hp _).trans hv)

def weight (a b : ℝ) : ℝ :=
  (a+b+Real.sqrt ((a-b)^2+4*a*b/3))/2

theorem weight_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a < weight a b ∧ b < weight a b := by
  have hs := Real.sqrt_nonneg ((a-b)^2+4*a*b/3)
  have hsq := Real.sq_sqrt (show 0 ≤ (a-b)^2+4*a*b/3 by positivity)
  unfold weight
  constructor <;> nlinarith only [hs,hsq,mul_pos ha hb]

theorem weight_boundary {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    3*(weight a b/a-1)*(weight a b/b-1) = 1 := by
  field_simp
  unfold weight
  linarith only [Real.sq_sqrt (show 0 ≤ (a-b)^2+4*a*b/3 by positivity)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem metric (U : OrthonormalBasis ι ℂ E) (Q : OrthonormalBasis α ℂ E)
    (R : OrthonormalBasis β ℂ E) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (cert : Split p (coords U Q) (coords U R))
    {N : ι → ι → ℂ} (hs : Supported p N) (ht : ∑ i, (N i i).re = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * variance p N (coords U Q) + b * variance p N (coords U R) ≤
      weight a b * energy p N := by
  let d := weight a b / a
  let e := weight a b / b
  have h := weight_gt ha hb
  have hd : 1 < d := (one_lt_div ha).mpr h.1
  have he : 1 < e := (one_lt_div hb).mpr h.2
  have hde : 1 ≤ 3*(d-1)*(e-1) := (weight_boundary ha hb).ge
  obtain ⟨s,hs₁,h₁⟩ := score hp hs (coords U Q) ((total U Q N).trans ht) d (by linarith)
  obtain ⟨t,ht₁,h₂⟩ := score hp hs (coords U R) ((total U R N).trans ht) e (by linarith)
  let H := observable (coords U Q) s + observable (coords U R) t
  have hadd : paired N H =
      paired N (observable (coords U Q) s) + paired N (observable (coords U R) t) := by
    simp only [H, paired, Pi.add_apply, mul_add, Complex.add_re, sum_add_distrib]
  have h0 := dual hp hs H
  rw [hadd] at h0
  have h₃ := bound hp cert hd hde s t hs₁ ht₁
  have hf : variance p N (coords U Q)/d + variance p N (coords U R)/e ≤ energy p N := by
    unfold H at h0
    linarith only [h₁,h₂,h₃,h0]
  have hw := ha.trans h.1
  dsimp only [d,e] at hf
  field_simp at hf
  linarith only [(div_le_iff₀ hw).mp hf]

end CQC.Tradeoff
