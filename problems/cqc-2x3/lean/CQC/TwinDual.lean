import CQC.TwinScores

/-! Leakage and dual-score inequalities on a plane. The frame hypothesis
is the 4/3 operator estimate on the uniform plane, in scalar form. -/

noncomputable section
namespace CQC.Twin

theorem dual_frame {q r dot l m l₀ m₀ w : ℝ}
    (hw : w < 1)
    (hframe : q+2*dot+r ≤ 4/3*(q+r+l₀+m₀))
    (hl : (1-w)*l₀ ≤ l) (hm : (1-w)*m₀ ≤ m) :
    2*dot ≤ (q+r)/3+4/(3*(1-w))*(l+m) := by
  have ht : 0 < 3*(1-w) := by linarith
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left hframe (sub_pos.mpr hw).le,hl,hm]

theorem leakage_CS (x y a b : ℝ) :
    (x*a+y*b)^2 ≤ (x^2+y^2)*(a^2+b^2) := by
  linarith only [sq_nonneg (x*b-y*a)]

theorem pay {S C ε w l m h : ℝ}
    (hw : w < 1) (hs : 0 < S) (hc : C = 3/4*(1-w)*(1-ε))
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hu : S ≤ C) (hv : h ≤ C*S) :
    4/(3*(1-w))*(S*l+h/S*m) ≤ (1-ε)*(l+m) := by
  have ha : 0 < 3*(1-w) := by linarith
  have hk : h/S ≤ C := (div_le_iff₀ hs).mpr hv
  rw [div_mul_eq_mul_div,div_le_iff₀ ha]
  rw [hc] at hu hk
  linarith only [mul_le_mul_of_nonneg_right hu hl,mul_le_mul_of_nonneg_right hk hm]

theorem use_frame {S C ε w l m h q r dot combined : ℝ}
    (hw : w < 1) (hs : 0 < S) (hc : C = 3/4*(1-w)*(1-ε))
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hu : S ≤ C) (hv : h ≤ C*S)
    (hk : combined ≤ h*m)
    (hf : 2*dot ≤ (S*q+r/S)/3+4/(3*(1-w))*(S*l+combined/S)) :
    2*dot-S*q/3-r/(3*S) ≤ (1-ε)*(l+m) := by
  have h₀ := pay hw hs hc hl hm hu hv
  have h₁ : combined/S ≤ h/S*m := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hk hs.le
  have h₂ : 0 ≤ 4/(3*(1-w)) := by
    have : 0 < 1-w := sub_pos.mpr hw
    positivity
  rw [show r/(3*S) = r/S/3 by field_simp; exact Or.inl (mul_comm _ _)]
  linarith only [h₀,hf,mul_le_mul_of_nonneg_left h₁ h₂]

theorem normalize_cost (α b X N U C : ℝ) :
    (α*b*X)^2+(α*N)^2-C*(α^2*U) = α^2*(b^2*X^2+N^2-C*U) := by ring

theorem optimal_variance {a b d t : ℝ} (h : 0 ≤ t) (hu : 0 ≤ d) (hl : t ≤ 1) :
    2*a*b-b^2-(1-t)*d ≤ a^2 ∧ 2*a*b-b^2-d ≤ 2*a*b-b^2-(1-t)*d := by
  constructor
  · linarith only [sq_nonneg (a-b),mul_nonneg (sub_nonneg.mpr hl) hu]
  · linarith only [mul_nonneg h hu]

end CQC.Twin
