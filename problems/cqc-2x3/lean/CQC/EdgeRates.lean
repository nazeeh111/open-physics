import CQC.EdgeTangent
import CQC.EdgeSlopes

/-! Lower bounds on the first slope and one-sided bounds on the second slope. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

variable {s t : ℝ}

theorem Near.radial_lower (p : Near s t) : 497/1000 ≤ D s := by
  have h := endpoint_bounds (by norm_num) p.1 p.high.lt
  have h₀ := (le_div_iff₀ (by norm_num : (0:ℝ) < 2*(999/1000))).mp h.1
  have h₁ := sub_pos.mpr p.high.lt
  have hv := scaled_log h₁ p.width (show (1:ℝ) ≤ 830/100 by norm_num)
    (by convert ln4000.le using 2; norm_num)
  rw [D,le_div_iff₀ (mul_pos (by norm_num) p.high.pos)]
  linarith only [mul_le_mul_of_nonneg_left h₀ h₁.le,hv,p.high.lt]

theorem Near.point_lower (p : Near s t) (θ : UnitParam) :
    497/1000*(1+θ.val*fraction s t) ≤ (1-s)*moment 0 1 (arg s t θ) := by
  have l := arg_down (s := s) p.2.1 θ
  have g := (arg_up (s := s) p.2.1 θ).trans_lt p.2.2
  have h : 497/1000 ≤ D (arg s t θ) := by
    rcases l.eq_or_lt with e|e
    · rw [← e];exact p.radial_lower
    exact p.radial_lower.trans (D_strict p.high.pos e g).le
  rw [first_moment (p.high.pos.trans_le l) g,fp,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr g)]
  have hi := sub_pos.mpr p.high.lt
  have hs : (1+θ.val*fraction s t)*(1-arg s t θ) ≤ 1-s := by
    unfold fraction arg
    have e : 1+θ.val*(t/(1-s)) = (1-s+θ.val*t)/(1-s) := by field_simp
    rw [e,div_mul_eq_mul_div,div_le_iff₀ hi]
    linarith only [sq_nonneg (θ.val*t)]
  linarith only [hs,mul_le_mul_of_nonneg_left h hi.le]

theorem slope_compare (p : Near s t) {X Y m n : ℝ}
    (hp : ∀ θ, 0 ≤ arg X Y θ)
    (he : ∀ θ : UnitParam, arg m n θ ≤ (1+θ.val*fraction s t)*arg X Y θ) :
    497/1000*(m+n/2) ≤ (1-s)*av 1 s t X Y := by
  rw [← avg_arg,av,← integral_const_mul,← integral_const_mul]
  apply integral_mono ((compact_int (arg_cont _ _)).const_mul _)
    ((term_int 1 p.high.pos.le p.2.1 p.2.2 X Y).const_mul _)
  intro θ
  simp only [term,pow_one]
  linarith only [he θ,mul_le_mul_of_nonneg_right (p.point_lower θ) (hp θ)]

theorem slope_bounds (p : Near s t) :
    lowerSlope s t ≤ (1-s)*(av 1 s t 1 0 - c*h t - coef s t) ∧
    0 ≤ av 1 s t 0 1 - av 1 0 t 0 1 - c*s*h₁ t ∧
    av 1 s t 0 1 - av 1 0 t 0 1 - c*s*h₁ t ≤ av 1 s t 1 0 - c*h t - coef s t := by
  have h0 := slope_compare (X := 1) (Y := 0) (m := 1) (n := fraction s t)
    p (by simp [arg]) (by simp [arg])
  have b (X Y : ℝ) (he : ∀ θ, 0 ≤ arg X Y θ) :
      497/1000*(X+Y/2) ≤ (1-s)*av 1 s t X Y := by
    apply slope_compare p he
    intro θ
    exact le_mul_of_one_le_left (he θ) (le_add_of_nonneg_right (mul_nonneg θ.property.1 p.frac.1))
  have h1 := b 0 1 (fun θ => by simpa [arg] using θ.property.1)
  have h2 := b 1 (-1) (fun θ => by simp only [arg,mul_neg,mul_one]; linarith only [θ.property.2])
  rw [linear_av p.high] at h2
  obtain ⟨_,_,hl,hu,_⟩ := h_small p.2.1 p.high.small
  obtain ⟨h3,h4,_⟩ := low_angles p.2.1 p.high.small
  have h5 : 0 ≤ av 1 0 t 0 1 + c*s*h₁ t :=
    add_nonneg h3 (mul_nonneg (mul_nonneg (by norm_num [c]) p.high.pos.le) hl)
  have h6 : av 1 0 t 0 1 + c*s*h₁ t ≤ 1 := by
    unfold c
    linarith only [h4,hu,mul_le_of_le_one_left hl p.high.lt.le]
  have h7 := cap_price p.1 p.2.1 p.2.2
  have ht := sub_pos.mpr p.high.lt
  refine ⟨?_,?_,?_⟩
  · unfold lowerSlope
    linarith only [h0,h7,p.frac.1]
  · apply nonneg_of_mul_nonneg_right _ ht
    linarith only [h1,mul_le_mul_of_nonneg_left h6 ht.le,p.width]
  apply le_of_mul_le_mul_left _ ht
  linarith only [h2,h7,mul_nonneg ht.le h5]

theorem Near.slopes (p : Near s t) :
    55 ≤ leftSlope s t ∧ 0 ≤ rightSlope s t ∧ rightSlope s t ≤ leftSlope s t ∧
    (1-s ≤ 1/2000 → 90 ≤ leftSlope s t) := by
  obtain ⟨a,b,d⟩ := slope_bounds p
  have h := mul_pos p.high.pos (sq_pos_of_pos p.high.pos_coef)
  have aux {k : ℝ} (hk : 0 ≤ k) (hc : k*((1-s)*coef s t^2) ≤ lowerSlope s t) :
      k ≤ leftSlope s t := by
    have ht := sub_pos.mpr p.high.lt
    have hi := mul_le_of_le_one_left (sq_nonneg (coef s t)) p.high.lt.le
    rw [leftSlope,le_div_iff₀ h]
    apply le_of_mul_le_mul_left _ ht
    linarith only [hc,a,mul_le_mul_of_nonneg_left hi (mul_nonneg ht.le hk)]
  exact ⟨aux (by norm_num) (price55 p),div_nonneg b h.le,div_le_div_of_nonneg_right d h.le,
    fun hd => aux (by norm_num) (price90 p hd)⟩

end CQC.Cover.Edge
