import CQC.VerticalDifferences
import CQC.VerticalFirst

/-! The interval implementation uses a nonnegative allowance for
the missing terms in a first difference. We construct a slope in
the indicated interval, without requiring the two arguments to be
distinct. -/
noncomputable section
namespace CQC.Cover.Vertical

def truncError (n : ℕ) (r : ℝ) :=
  r^(n-1)*((n:ℝ)+1/(1-r))/(1-r)

theorem rate_bound {r : ℝ} (hr : 0 ≤ r) (hd : r < 1) (n : ℕ) :
    tailRate n r ≤ truncError n r := by
  have h : 0 < 1-r := sub_pos.mpr hd
  have he : r^n ≤ r^(n-1) := pow_le_pow_of_le_one hr hd.le (Nat.sub_le _ _)
  have hp := div_le_div_of_nonneg_right he (sq_nonneg (1-r))
  unfold tailRate truncError
  refine (add_le_add le_rfl hp).trans_eq ?_
  field_simp
  ring

theorem quotient {x y k ε : ℝ} (he : 0 ≤ ε)
    (hp : 0 ≤ x → Encloses x ε (x*k) y)
    (hm : x ≤ 0 → Encloses (-x) ε (-x*k) (-y)) :
    ∃ d, k ≤ d ∧ d ≤ k+ε ∧ y=x*d := by
  rcases lt_trichotomy 0 x with h|h|h
  · obtain ⟨hl,hu⟩ := hp h.le
    refine ⟨y/x, (le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_,(mul_div_cancel₀ _ h.ne').symm⟩
    · linarith only [hl]
    linarith only [hu]
  · subst x
    obtain ⟨hl,hu⟩ := hp le_rfl
    exact ⟨k,le_rfl,le_add_of_nonneg_right he,by linarith only [hl,hu]⟩
  have ha := neg_pos.mpr h
  obtain ⟨hl,hu⟩ := hm h.le
  refine ⟨-y/(-x),(le_div_iff₀ ha).mpr ?_,(div_le_iff₀ ha).mpr ?_,?_⟩
  · linarith only [hl]
  · linarith only [hu]
  rw [neg_div_neg_eq,mul_div_cancel₀ _ h.ne]

theorem Encloses.extend {d ε q x ε' : ℝ} (h : Encloses d ε q x) (hd : 0 ≤ d)
    (he : ε ≤ ε') : Encloses d ε' q x :=
  ⟨h.1,h.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hd))⟩

variable {s t w v r : ℝ}

theorem x_slope (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 ≤ w) (h₀ : s+t ≤ r)
    (h₁ : w+t ≤ r) (hd : r < 1) (n : ℕ) :
    let k := partialSum (deltaX s t w) n
    ∃ d, k ≤ d ∧ d ≤ k+truncError n r ∧ W w t-W s t=(w-s)*d := by
  have hr := (add_nonneg hs ht).trans h₀
  have he := rate_bound hr hd n
  have hp : 0 ≤ truncError n r := by
    have h := sub_pos.mpr hd
    unfold truncError
    positivity
  refine quotient hp ?_ ?_
  · intro hx
    have h := (first_differences hs ht (sub_nonneg.mp hx) le_rfl h₁ hd n).2.1
    rw [add_sub_add_right_eq_sub,delta_x] at h
    exact h.extend hx he
  intro hx
  have h := (first_differences hw ht (sub_nonpos.mp hx) le_rfl h₀ hd n).2.1
  rw [add_sub_add_right_eq_sub] at h
  rw [neg_mul,← delta_x,neg_sub,neg_sub,neg_sub]
  exact h.extend (sub_nonneg.mpr (sub_nonpos.mp hx)) he

theorem y_slope (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : 0 ≤ v) (h₀ : s+t ≤ r)
    (h₁ : s+v ≤ r) (hd : r < 1) (n : ℕ) :
    let k := partialSum (deltaY s t v) n
    ∃ d, k ≤ d ∧ d ≤ k+truncError n r ∧ W s v-W s t=(v-t)*d := by
  have hr := (add_nonneg hs ht).trans h₀
  have he := rate_bound hr hd n
  have hp : 0 ≤ truncError n r := by
    have h := sub_pos.mpr hd
    unfold truncError
    positivity
  refine quotient hp ?_ ?_
  · intro hv'
    have h := (first_differences hs ht le_rfl (sub_nonneg.mp hv') h₁ hd n).2.1
    rw [add_sub_add_left_eq_sub,delta_y] at h
    exact h.extend hv' he
  intro hv'
  have h := (first_differences hs hv le_rfl (sub_nonpos.mp hv') h₀ hd n).2.1
  rw [add_sub_add_left_eq_sub] at h
  rw [neg_mul,← delta_y,neg_sub,neg_sub,neg_sub]
  exact h.extend (sub_nonneg.mpr (sub_nonpos.mp hv')) he

end CQC.Cover.Vertical
