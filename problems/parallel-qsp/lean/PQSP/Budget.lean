import PQSP.Threads

/-! Charge a balanced tree geometrically, without logarithms. -/
noncomputable section
namespace PQSP

def exponent : ℕ := 122472
def unitPrice (M : ℕ) : ℝ := Real.exp 2 * (40*(M:ℝ))^exponent
def treePrice (M k : ℕ) : ℝ := unitPrice M ^ (k-1)

lemma price_nn (M k : ℕ) : 0 ≤ treePrice M k := by
  unfold treePrice unitPrice
  positivity

lemma budget_split {M a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ≤ b) (h' : b ≤ a+1) :
    ((a+b:ℕ):ℝ)^exponent * envelope ((a+b)*M) ≤
    unitPrice M * (a:ℝ)^exponent * (b:ℝ)^exponent := by
  have h1 : (a:ℝ) ≤ b := by exact_mod_cast h
  have h2 : (b:ℝ) ≤ (a:ℝ)+1 := by exact_mod_cast h'
  have h3 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h4 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have he : ((a:ℝ)+b)*((a:ℝ)+b) ≤ 5*a*b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_le_mul h3 h4 (by norm_num) (by positivity)]
  have he' : ((a+b:ℕ):ℝ)*(8*(((a+b)*M:ℕ):ℝ)) ≤
      40*(M:ℝ)*a*b := by
    push_cast
    convert mul_le_mul_of_nonneg_right he (show 0 ≤ 8*(M:ℝ) by positivity) using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he' exponent)
    (Real.exp_pos 2).le
  simp only [mul_pow] at hh
  change _ * (Real.exp 2 * (8*(((a+b)*M:ℕ):ℝ))^exponent) ≤ _
  unfold unitPrice
  simp only [mul_pow]
  generalize exponent = q at hh ⊢
  convert hh using 1 <;> ring

lemma combine_budget {M a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ≤ b) (h' : b ≤ a+1)
    {f g u v w : ℝ} (hg : 0 ≤ g) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hl : (a:ℝ)^exponent * f ≤ treePrice M a * u)
    (hr : (b:ℝ)^exponent * g ≤ treePrice M b * v)
    (hp : u*v ≤ envelope ((a+b)*M)*w) :
    ((a+b:ℕ):ℝ)^exponent * (f*g) ≤ treePrice M (a+b)*w := by
  have ha' : 0 < (a:ℝ)^exponent := by positivity
  have hb' : 0 < (b:ℝ)^exponent := by positivity
  have hm := mul_le_mul hl hr (mul_nonneg hb'.le hg) (mul_nonneg (price_nn _ _) hu)
  have H := mul_le_mul_of_nonneg_left hp (mul_nonneg (price_nn M a) (price_nn M b))
  have h1 : ((a:ℝ)^exponent * f)*((b:ℝ)^exponent * g) ≤
      treePrice M a * treePrice M b * (envelope ((a+b)*M)*w) :=
    hm.trans (by convert H using 1 ; ac_rfl)
  have he : treePrice M (a+b) = treePrice M a * treePrice M b * unitPrice M := by
    unfold treePrice
    rw [← pow_add,← pow_succ,show a-1+(b-1)+1=a+b-1 by omega]
  rw [he]
  apply le_of_mul_le_mul_left _ (mul_pos ha' hb')
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((a+b:ℕ):ℝ)^exponent by positivity)
  have h3 := mul_le_mul_of_nonneg_right (budget_split (M := M) ha hb h h')
    (mul_nonneg (mul_nonneg (price_nn M a) (price_nn M b)) hw)
  refine le_trans ?_ (le_trans h2 ?_)
  · exact le_of_eq (by ac_rfl)
  · generalize exponent = q at h3 ⊢
    convert h3 using 1 <;> ac_rfl
end PQSP
