import CQC.AssembleAtoms

/-! Positive scalar and two-moment weights on a rectangle. The
mixed entry of a moment triple may have either sign. Zero diagonal
entries are included. -/
noncomputable section
namespace CQC.Cover.Boxes

def interpolate (x z a b d e : ℝ) :=
  a+x*(d-a)+z*(b-a)+x*z*(e-b-(d-a))

theorem interpolate_ok {x z a b d e : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ interpolate x z a b d e := by
  rw [interpolate,show e-b-(d-a)=e-b-d+a by ring]
  exact CQC.Cover.bilinear ha hb hd he hx.1 hx.2 hz.1 hz.2

namespace Weight

def plus (p q : Weight) : Weight := ⟨p.a+q.a,p.b+q.b,p.d+q.d⟩
def scale (r : ℝ) (p : Weight) : Weight := ⟨r*p.a,r*p.b,r*p.d⟩

def blend (x z : ℝ) (p q v w : Weight) : Weight :=
  ⟨interpolate x z p.a q.a v.a w.a,interpolate x z p.b q.b v.b w.b,
   interpolate x z p.d q.d v.d w.d⟩

variable {p q v w : Weight} {r x z : ℝ}

theorem Valid.scale (h : p.Valid) (hr : 0 ≤ r) : (Weight.scale r p).Valid := by
  refine ⟨mul_nonneg hr h.1,mul_nonneg hr h.2.1,?_⟩
  dsimp only [Weight.scale]
  linarith only [mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg r)]

theorem Valid.plus (hp : p.Valid) (hq : q.Valid) : (Weight.plus p q).Valid := by
  have h₁ := mul_nonneg hp.1 hq.2.1
  have h₂ := mul_nonneg hq.1 hp.2.1
  have h₃ := mul_le_mul hp.2.2 hq.2.2 (sq_nonneg _) (mul_nonneg hp.1 hp.2.1)
  have h₄ : (2*p.b*q.b)^2 ≤ (p.a*q.d+q.a*p.d)^2 := by
    linarith only [h₃,sq_nonneg (p.a*q.d-q.a*p.d)]
  have h₅ : 2*p.b*q.b ≤ p.a*q.d+q.a*p.d := by
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (add_nonneg h₁ h₂)).mp
      (by rwa [sq_abs]))
  refine ⟨add_nonneg hp.1 hq.1,add_nonneg hp.2.1 hq.2.1,?_⟩
  dsimp only [Weight.plus]
  linarith only [h₅,hp.2.2,hq.2.2]

theorem blend_eq (x z : ℝ) (p q v w : Weight) :
    blend x z p q v w =
      plus (scale (1-x) (plus (scale (1-z) p) (scale z q)))
        (scale x (plus (scale (1-z) v) (scale z w))) := by
  simp only [blend,plus,scale,interpolate]
  congr 1 <;> ring

theorem Valid.blend (hp : p.Valid) (hq : q.Valid) (hv : v.Valid) (hw : w.Valid)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    (Weight.blend x z p q v w).Valid := by
  rw [blend_eq]
  have h := sub_nonneg.mpr hz.2
  exact (((hp.scale h).plus (hq.scale hz.1)).scale (sub_nonneg.mpr hx.2)).plus
    (((hv.scale h).plus (hw.scale hz.1)).scale hx.1)

end Weight
end CQC.Cover.Boxes
