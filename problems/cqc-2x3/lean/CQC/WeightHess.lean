import CQC.WeightPlane

/-! Weighted two-axis bound on second variations. -/

noncomputable section
namespace CQC.Hidden.Weights

def diagonal (s a x : ℝ) := f s - a/(1-x^2)

def pairQ (s a b x y u v : ℝ) :=
  diagonal s a x*u^2+diagonal s b y*v^2+2*fp s*(x*u+y*v)^2

def PairTest (a b : ℝ) : Prop :=
  ∀ x y u v : ℝ, 0 < x^2+y^2 → x^2+y^2 < 1 → 0 ≤ pairQ (x^2+y^2) a b x y u v

def det (a b p q s : ℝ) :=
  (f s + 2*fp s*p - a/(1-p)) * (f s + 2*fp s*q - b/(1-q)) - (2*fp s)^2*p*q

set_option maxHeartbeats 800000 in
theorem det_ident {a b p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < s)
    (ht : s < 1) (he : s = p+q) :
    s*(1-s)*(1-p)*(1-q)*det a b p q s = affine a b p q s (f s) := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 1-q := by linarith
  have h₃ := fp_identity hs ht
  have hl : (1-p)*(f s + 2*fp s*p - a/(1-p)) = (1-p)*(f s+2*fp s*p)-a := by
    rw [mul_sub,mul_div_cancel₀ _ h₁.ne']
  have hr : (1-q)*(f s + 2*fp s*q - b/(1-q)) = (1-q)*(f s+2*fp s*q)-b := by
    rw [mul_sub,mul_div_cancel₀ _ h₂.ne']
  have ha : (1-p)*(1-q)*det a b p q s =
      ((1-p)*(f s+2*fp s*p)-a)*((1-q)*(f s+2*fp s*q)-b)
        - (1-p)*(1-q)*(2*fp s)^2*p*q := by
    rw [← hl,← hr]
    unfold det
    ring
  rw [mul_assoc (s*(1-s)) (1-p),mul_assoc (s*(1-s)) _ (det _ _ _ _ _),ha]
  unfold affine
  subst s
  linear_combination ((p+q)*(1-p)*(1-q)*f (p+q)-q*a*(1-q)-p*b*(1-p))*h₃

theorem two_axes {a b : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (ha : a ≤ 1)
    (hb : b ≤ 1) (test : Good a b) : PairTest a b := by
  intro x y u v hs ht
  let s := x^2+y^2
  have ha' := diag_nonneg ha (sq_nonneg x) hs ht (le_add_of_nonneg_right (sq_nonneg _))
  have hb' := diag_nonneg hb (sq_nonneg y) hs ht (le_add_of_nonneg_left (sq_nonneg _))
  have hm := affine_bound ha₀ hb₀ ha hb (sq_nonneg x) (sq_nonneg y) hs ht rfl test
  rw [← det_ident (sq_nonneg x) (sq_nonneg y) hs ht rfl] at hm
  have h₁ : 0 < 1-x^2 := by linarith [sq_nonneg y]
  have h₂ : 0 < 1-y^2 := by linarith [sq_nonneg x]
  have hh := nonneg_of_mul_nonneg_right hm
    (mul_pos (mul_pos (mul_pos hs (sub_pos.mpr ht)) h₁) h₂)
  unfold det at hh
  have hc : (4*fp s*x*y)^2 ≤
      4*(f s+2*fp s*x^2-a/(1-x^2))*(f s+2*fp s*y^2-b/(1-y^2)) := by
    dsimp only [s]
    linarith only [hh]
  have hv := square_sum (x := u) (y := v) ha' hb' hc
  dsimp only [s] at hv
  unfold pairQ diagonal
  linarith only [hv]

theorem swapped {a b : ℝ} (ht : PairTest a b) : PairTest b a := by
  intro x y u v hs hh
  rw [add_comm] at hs hh
  have h₀ := ht y x v u hs hh
  rw [add_comm (y^2)] at h₀
  unfold pairQ at h₀ ⊢
  linarith only [h₀]

end CQC.Hidden.Weights
