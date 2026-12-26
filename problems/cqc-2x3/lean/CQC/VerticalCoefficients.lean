import CQC.VerticalSeries

/-! The two inner series for D and W. Nonnegative coefficients
allow one integration at a time, even at a zero argument. -/
noncomputable section
namespace CQC.Cover.Vertical
open Set Finset CQC.Small

def coefficientD (a b : ℝ) (n : ℕ) :=
  convolution n a (a+b) - c*b^n

def coefficientW (a b : ℝ) (n : ℕ) :=
  ((n:ℝ)+1)*((a+b)^n - c*b^n)

def termD (a b : ℝ) (n : ℕ) := coefficientD a b n / (2*(n:ℝ)+3)
def termW (a b : ℝ) (n : ℕ) := coefficientW a b n / (2*(n:ℝ)+3)

variable {a b : ℝ}

theorem coefficient_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ coefficientD a b n ∧ 0 ≤ coefficientW a b n := by
  have h := pow_le_pow_left₀ hb (le_add_of_nonneg_left ha) n
  have he : c*b^n ≤ (a+b)^n := by
    exact le_trans (mul_le_of_le_one_left (pow_nonneg hb _) (by norm_num [c])) h
  have hp : (a+b)^n ≤ convolution n a (a+b) := by
    have hl := single_le_sum (s := range (n+1)) (f := fun i => a^i*(a+b)^(n-i))
      (fun i _ => by positivity) (mem_range.mpr (Nat.zero_lt_succ n))
    simpa only [convolution,pow_zero,one_mul,Nat.sub_zero] using hl
  exact ⟨sub_nonneg.mpr (he.trans hp),mul_nonneg (by positivity) (sub_nonneg.mpr he)⟩

theorem coefficient_le (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    termD a b n ≤ (a+b)^n ∧ termW a b n ≤ (a+b)^n := by
  have he : convolution n a (a+b) ≤ ((n:ℝ)+1)*(a+b)^n := by
    have e (i : ℕ) (hi : i ∈ range (n+1)) : a^i*(a+b)^(n-i) ≤ (a+b)^n := by
      have hk := pow_le_pow_left₀ ha (le_add_of_nonneg_right hb) i
      have hl := mul_le_mul_of_nonneg_right hk (pow_nonneg (add_nonneg ha hb) (n-i))
      rwa [← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))] at hl
    simpa only [convolution,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      using sum_le_sum e
  have h : 0 ≤ c*b^n := mul_nonneg (by norm_num [c]) (pow_nonneg hb _)
  have h1 : 0 ≤ ((n:ℝ)+2)*(a+b)^n := by positivity
  unfold termD termW coefficientD coefficientW
  constructor <;> rw [div_le_iff₀ (by positivity : 0 < 2*(n:ℝ)+3)]
  · linarith only [he,h,h1]
  linarith only [h1,mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) h]

theorem series_D (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a+b < 1) :
    HasSum (termD a b) (D a b) := by
  apply moment_series (mean_D ha hb hd) _ (fun n => (coefficient_pos ha hb n).1)
  intro r hr
  have h := geom_R hr ha (add_nonneg ha hb) (by linarith) hd
  have h₀ : HasSum (fun n : ℕ => (r*b)^n) (R r b) := by
    rw [R,one_div]
    exact hasSum_geometric_of_lt_one (mul_nonneg hr.1 hb)
      ((mul_le_of_le_one_left hb hr.2).trans_lt (by linarith))
  have he := (h.sub (h₀.mul_left c)).mul_left r
  have e (n : ℕ) : r*(r^n*convolution n a (a+b)-c*(r*b)^n) = r^(n+1)*coefficientD a b n := by
    rw [coefficientD,pow_succ,mul_pow]; ring
  simp only [e] at he
  exact he

theorem series_W (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a+b < 1) :
    HasSum (termW a b) (rate a b) := by
  apply moment_series (mean_rate ha hb hd) _ (fun n => (coefficient_pos ha hb n).2)
  intro r hr
  have hh := add_nonneg ha hb
  have h := geom_R hr hh hh hd hd
  have h₀ := geom_R hr hb hb (by linarith) (by linarith)
  have he := (h.sub (h₀.mul_left c)).mul_left r
  have e (n : ℕ) : r*(r^n*convolution n (a+b) (a+b)-c*(r^n*convolution n b b)) =
      r^(n+1)*coefficientW a b n := by
    rw [coefficientW,pow_succ,convolution_self,convolution_self]
    ring
  simp only [e] at he
  rw [slope,sq,sq]
  exact he

end CQC.Cover.Vertical
