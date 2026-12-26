import CQC.EdgeProjection

/-! Quantitative tangent domination for the signed coordinates throughout the disk. -/

noncomputable section
namespace CQC.Cover.Edge
open Set Filter Topology MeasureTheory
open CQC.MomentLift CQC.Hidden

def allowance (x z u v : ℝ) :=
  reciprocal (x^2) (z^2) - 2*x*leftSlope (x^2) (z^2)*(u-x) -
    2*z*rightSlope (x^2) (z^2)*(v-z) - 38*(u-x)^2

variable {x z u v : ℝ}

theorem high_allow (p : Tall x z) (hd : u^2+v^2 < 1) (hu : 49/50 ≤ u^2) :
    reciprocal (u^2) (v^2) ≤ allowance x z u v := by
  have h := tangent p.near.high (show High (u^2) (v^2) from ⟨hu,sq_nonneg _,hd⟩)
  obtain ⟨a,b,_⟩ := p.near.slopes
  unfold allowance
  linarith only [h,mul_nonneg b (sq_nonneg (v-z)),
    mul_le_mul_of_nonneg_right a (sq_nonneg (u-x)),sq_nonneg (u-x)]

theorem low_allow (p : Tall x z) (hd : u^2+v^2 < 1) (hu : u^2 < 49/50) :
    reciprocal (u^2) (v^2) ≤ allowance x z u v := by
  have hw : 1/100 ≤ 1-u := by nlinarith only [hu]
  have hw' : (u-x)^2 ≤ (1-u)^2 := by
    have a : u ≤ x := by linarith only [hw,p.1]
    nlinarith only [a,p.lt]
  have step {j : ℝ} (h1 : 54/100 ≤ j) (h2 : j ≤ 8/10)
      (hm : 2*(32/1000)^2 ≤ (1999/2000-j)^2*(1-u)) :
      band j (1-u) ≤ allowance x z u v := by
    have ht := geometry p hd hw h1 h2 hm
    have he := window_bound p hw h1
    unfold allowance band
    dsimp only at ht
    linarith only [ht,he,hw']
  rcases le_total (1-u) (3/10) with h|h
  · exact (first_bands (sq_nonneg v) hd hw h).trans
      (step le_rfl (by norm_num) (by linarith only [hw]))
  exact (last_band (sq_nonneg v) hd h).trans
    (step (by norm_num) le_rfl (by linarith only [h]))

theorem upper_support (p : Tall x z) (hd : u^2+v^2 < 1) :
    reciprocal (u^2) (v^2) ≤ allowance x z u v := by
  rcases le_or_gt (49/50) (u^2) with e|e
  · exact high_allow p hd e
  exact low_allow p hd e

theorem signed_support (hx : 1999/2000 ≤ |x|) (hz : x^2+z^2 < 1) (hd : u^2+v^2 < 1) :
    reciprocal (u^2) (v^2) ≤ allowance x z u v := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx
    exact upper_support ⟨hx,hz⟩ hd
  rw [abs_of_nonpos h] at hx
  have e := upper_support (x := -x) (z := z) (u := -u) (v := v)
    ⟨hx,by rwa [neg_sq]⟩ (by rwa [neg_sq])
  unfold allowance at e ⊢
  rw [neg_sq,neg_sq] at e
  linarith only [e]

end CQC.Cover.Edge
