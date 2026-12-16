import Cloning.Bounds

/-! Consequence of a limiting Gram and variation certificate. The
noncommutative expansion and the analytic justification for the
hypotheses are outside this file. -/
namespace Cloning.Variational
noncomputable section

/-- A square-root-free one-sided Taylor test. The coefficient of t in
the deficit has already vanished. Uniform cubic remainders allow this
test after passing to the limiting moments. -/
theorem limitingSign (q C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ q + t*C) : 0 ≤ q := by
  by_contra! hn
  by_cases h1 : C ≤ -q/2
  · have ht := h 1 (by norm_num) le_rfl
    linarith
  · have hc' : 0 < 2*C := by linarith
    have hp : 0 < -q / (2*C) := div_pos (by linarith) hc'
    have hh : -q / (2*C) ≤ 1 := (div_le_iff₀ hc').mpr (by linarith)
    have ht := h _ hp hh
    have he := div_mul_cancel₀ (-q) hc'.ne'
    linarith only [he,ht,hn]

/-- The exact coefficient expansion gives a bound on the objective plus
the total variation form. The latter is evaluated at a fixed B. Its
difference from evaluation at the true optimum is (B-4*p)*A. -/
theorem bootstrap (p B D A T Q R : ℝ) (hd : 0 < D)
    (ha : 0 ≤ A) (hat : A ≤ T) (ht : 4*T ≤ D)
    (hQ : (B-4*p)*A ≤ Q) (hx : 4*D*p + 4*Q ≤ R)
    (hR : R < B*D) : p ≤ R/(4*D) := by
  have small : 4*p < B := by
    by_contra! bad
    have h := mul_nonneg (sub_nonneg.mpr bad)
      (sub_nonneg.mpr (show 4*A ≤ D by linarith only [hat,ht]))
    linarith only [h,hQ,hx,hR]
  have hq := (mul_nonneg (sub_nonneg.mpr small.le) ha).trans hQ
  apply (le_div_iff₀ (by positivity : 0 < 4*D)).mpr
  linarith only [hq,hx]

/-- S = D^2 is the squared integer scale. a and b are the two
symmetrized diagonal moments. No earlier numerical upper bound occurs. -/
theorem residual {ι : Type*} [Fintype ι] (c m : ι → ℝ)
    (p B S A T Q u v a b R : ℝ) (hs : 0 < S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 2*a+2*b=1)
    (hm : ∀ i, |m i| ≤ 1/2) (hr : ∑ i, |c i| ≤ R)
    (hA : 0 ≤ A) (hat : A ≤ T) (hT : 4*T ≤ S)
    (hQ : (B-4*p)*A ≤ Q)
    (hx : 4*S*p+4*Q = u*a+v*b+∑ i, c i*m i)
    (hu : max u v + R < 2*B*S) :
    p ≤ (max u v+R)/(8*S) := by
  have h1 : ∑ i, c i*m i ≤ R*(1/2) := by
    calc
      _ ≤ ∑ i, |c i| * (1/2) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ |c i*m i| := le_abs_self _
          _ = |c i| * |m i| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hm i) (abs_nonneg _)
      _ = (∑ i, |c i|) * (1/2) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right (le_max_left u v) ha
  have h3 := mul_le_mul_of_nonneg_right (le_max_right u v) hb
  have h4 : 4*S*p+4*Q ≤ (max u v+R)/2 := by
    linarith only [h1,h2,h3,hx, congrArg (fun y => max u v * y) ht]
  have hz := bootstrap p B S A T Q _ hs hA hat hT hQ h4
    (by linarith only [hu])
  rw [div_div,show (2:ℝ)*(4*S)=8*S by ring] at hz
  exact hz

def D2 : ℝ := (10^14)^2
def T0 : ℝ := 486333484233480411054080000
def d0 : ℝ := 45991962854065677338009322608
def d1 : ℝ := 45991980198540876169100125104
def errorSum : ℝ := 2926790100177587141544
def result : ℝ := 91983948513304816060781332261 / 160000000000000000000000000000

/-- Weighted version. The endpoint mass is at least 7/32 and the two
mixed masses dominate it. The moment bound comes from Cauchy–Schwarz
over the same symmetries as those used to obtain the masses. -/
theorem weighted {ι : Type*} [Fintype ι] (c m : ι → ℝ)
    (p B S A T Q u v a b R : ℝ) (hs : 0 < S)
    (ha : 7/32 ≤ a) (hb : a ≤ b) (ht : 2*a+2*b=1)
    (hm : ∀ i, |m i| ≤ max a b) (hr : ∑ i, |c i| ≤ R)
    (hA : 0 ≤ A) (hat : A ≤ T) (hT : 4*T ≤ S)
    (hQ : (B-4*p)*A ≤ Q)
    (hx : 4*S*p+4*Q = u*a+v*b+∑ i, c i*m i)
    (hu : u ≤ v) (hsmall : 7*u+9*(v+R) < 32*B*S) :
    p ≤ (7*u+9*(v+R))/(128*S) := by
  have cap : max a b ≤ 9/32 := by rw [max_eq_right hb]; linarith only [ha,ht]
  have h1 : ∑ i, c i*m i ≤ R*(9/32) := by
    calc
      _ ≤ ∑ i, |c i| * (9/32) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ |c i*m i| := le_abs_self _
          _ = |c i| * |m i| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left ((hm i).trans cap) (abs_nonneg _)
      _ = (∑ i, |c i|) * (9/32) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)
  have h4 : 4*S*p+4*Q ≤ (7*u+9*(v+R))/32 := by
    linarith only [h1,h2,hx, congrArg (fun y => v * y) ht]
  have hz := bootstrap p B S A T Q _ hs hA hat hT hQ h4
    (by linarith only [hsmall])
  rw [div_div,show (32:ℝ)*(4*S)=128*S by ring] at hz
  exact hz

/-- The exact implication for the published factors. The proof requires
the coefficient identity, limiting mass and variation inequalities,
but no prior numerical upper certificate. -/
theorem concrete {ι : Type*} [Fintype ι] (c m : ι → ℝ)
    (p A Q a b : ℝ) (ha : 7/32 ≤ a) (hb : a ≤ b) (ht : 2*a+2*b=1)
    (hm : ∀ i, |m i| ≤ max a b) (hr : ∑ i, |c i| ≤ errorSum)
    (hA : 0 ≤ A) (hat : A ≤ T0)
    (hQ : (23013/10000-4*p)*A ≤ Q)
    (hx : 4*D2*p+4*Q = d0*a+d1*b+∑ i, c i*m i) :
    p ≤ result := by
  have h := weighted c m p (23013/10000) D2 A T0 Q d0 d1 a b errorSum
    (by norm_num [D2]) ha hb ht hm hr hA hat (by norm_num [D2,T0]) hQ hx
    (by norm_num [d0,d1]) (by norm_num [d0,d1,D2,errorSum])
  have hi : (7*d0+9*(d1+errorSum))/(128*D2) = result := by
    norm_num [d0,d1,D2,errorSum,result]
  exact h.trans_eq hi

/-- Strict comparisons with the earlier unconditional calculation in this
directory and the reported comparison value in the literature. -/
theorem improves :
    result < 574899679/10^9 ∧ result < 5749/10000 ∧
    result < 574950002/10^9 ∧ result < 57524568562765334/10^17 ∧
    result < Certificate.bound ∧ result < 23/40 := by
  norm_num [result,Certificate.bound]


end
end Cloning.Variational
