import CQC.TrineEnergy

/-! Saturation of the three-point inequality occurs when one transverse
projection has magnitude one. The polynomial argument uses only the two
moments of the three cosines. -/
open Set CQC.Hidden
noncomputable section
namespace CQC.Trine
set_option maxHeartbeats 3000000

structure Angles (u v w : ℝ) : Prop where
  center : u+v+w = 0
  second : u^2+v^2+w^2 = 3/2

variable {u v w a b : ℝ}

theorem Angles.turn (h : Angles u v w) : Angles v w u :=
  ⟨by linarith only [h.center], by linarith only [h.second]⟩

theorem Angles.bound (h : Angles u v w) : u^2 ≤ 1 := by
  have e : (v+w)^2 = u^2 := by rw [show v+w = -u by linarith only [h.center],neg_sq]
  nlinarith only [h.second,e,sq_nonneg (v-w)]

theorem Angles.pairs (h : Angles u v w) :
    u^2*v^2 + v^2*w^2 + w^2*u^2 = 9/16 := by
  have e : u*v+v*w+w*u = -3/4 := by
    nlinarith only [h.second,congrArg (fun x : ℝ => x^2) h.center]
  have q := congrArg (fun x : ℝ => x^2) e
  dsimp only at q
  linear_combination q - 2*u*v*w*h.center

theorem Angles.identity (h : Angles u v w) (x y : ℝ) :
    (x-y*u^2)*(x-y*v^2)*(x-y*w^2) =
    (x-y)*(x-y/4)^2+y^3*(1-u^2)*(1-v^2)*(1-w^2) := by
  linear_combination (y^3-x^2*y)*h.second + (x*y^2-y^3)*h.pairs

theorem Angles.product (h : Angles u v w) (a : ℝ) (b : ℝ) (t : ℝ)
    (hb : 0 ≤ b) (ht : 0 ≤ t) :
    prod3 (a+b) (a+b/4) (a+b/4) t ≤
    prod3 (a+b*u^2) (a+b*v^2) (a+b*w^2) t := by
  have q := h.identity (1-t*a) (t*b)
  have hu := sub_nonneg.mpr h.bound
  have hv := sub_nonneg.mpr h.turn.bound
  have hw := sub_nonneg.mpr h.turn.turn.bound
  have e : 0 ≤ (t*b)^3*(1-u^2)*(1-v^2)*(1-w^2) := by positivity
  unfold prod3
  linarith only [q,e]

theorem member (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 1) (hu : u^2 ≤ 1) :
    a+b*u^2 ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, by linarith only [hr, mul_le_of_le_one_right hb hu]⟩

theorem Angles.maximum (h : Angles u v w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 1) :
    energy (a+b*u^2)+energy (a+b*v^2)+energy (a+b*w^2) ≤
      energy (a+b)+2*energy (a+b/4) := by
  have hq : a+b/4 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  rw [two_mul,← add_assoc]
  exact compare (member ha hb hr h.bound) (member ha hb hr h.turn.bound)
    (member ha hb hr h.turn.turn.bound) ⟨by positivity,hr⟩ hq hq
    (fun t ht => h.product a b t hb ht.1)

theorem middle (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 1) :
    2*energy (a+b/2) ≤ energy a+energy (a+b) := by
  have hq : a+b/2 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  rw [two_mul]
  apply pair_compare hq hq ⟨ha,by linarith⟩ ⟨by positivity,hr⟩
  intro t _
  linarith only [sq_nonneg (t*b)]

theorem quarter (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 1) :
    4*energy (a+b/4) ≤ 3*energy a+energy (a+b) := by
  have h := middle ha (show 0 ≤ b/2 by positivity) (by linarith)
  rw [show b/2/2=b/4 by ring] at h
  linarith only [h,middle ha hb hr]

theorem translate (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ 1) :
    energy b-energy (b/4) ≤ energy (a+b)-energy (a+b/4) := by
  have p : energy b + energy (a+b/4) ≤ energy (a+b)+energy (b/4) := by
    apply pair_compare ⟨hb,by linarith⟩ ⟨by positivity,by linarith⟩
      ⟨by positivity,hr⟩ ⟨by positivity,by linarith⟩
    intro t _
    linarith only [show 0 ≤ t^2*a*b by positivity]
  linarith only [p]

#print axioms Angles.bound
#print axioms Angles.pairs
#print axioms Angles.identity
#print axioms Angles.product
#print axioms Angles.maximum
#print axioms quarter
#print axioms translate
end CQC.Trine
