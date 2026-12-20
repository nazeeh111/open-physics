import CQC.TwinPencil
import Mathlib.Tactic.FieldSimp

/-! The spatial quadratic form and the two extreme values of the
reciprocal parameter used for a closed range of transverse components. -/

noncomputable section
namespace CQC.Twin

structure Spatial where
  D : ℝ
  E : ℝ
  F : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  t : ℝ
  K : ℝ
  L : ℝ
  v : ℝ

namespace Spatial

def table (A : Spatial) (m : ℝ) : Pencil :=
  let Z := A.t^2*A.K + m*A.d
  ⟨A.D+A.t^2*A.K+Z*A.v^2-2*A.t*A.v*A.L, Z*A.v-A.t*A.L, A.D,
   A.E+A.L+m*A.e*A.v^2-A.t*A.K*A.v, m*A.e*A.v-A.t*A.K,
   A.K+A.F+m*A.f*A.v^2, A.g, Z⟩

def along (A : Spatial) (s x y : ℝ) := A.v*x+s*y

def cost (A : Spatial) (s x y z : ℝ) :=
  let q := A.along s x y
  A.D*(x^2+y^2)+2*A.E*x*z+(A.F+A.g*s^2)*z^2 +
  A.K*((z-A.t*q)^2+(A.t*x)^2)+2*A.L*(z-A.t*q)*x

def slope (A : Spatial) (s x y z : ℝ) :=
  let q := A.along s x y
  A.d*q^2+2*A.e*q*(A.v*z)+A.f*(A.v*z)^2

theorem evaluation (A : Spatial) (m s x y z : ℝ) :
    (A.table m).form s x y z = A.cost s x y z + m*A.slope s x y z := by
  simp only [table,Pencil.form,quad,cost,slope,along]
  ring

def scale (v b : ℝ) := (21/25)/(1-v^2-b)

theorem scale_mono {v b c : ℝ} (h : b ≤ c) (hc : v^2+c < 1) :
    scale v b ≤ scale v c := by
  unfold scale
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

structure Cell (A : Spatial) (l r : ℝ) : Prop where
  positive : 0 ≤ A.D
  domain : A.v^2+r < 1
  left : (A.table (scale A.v l)).Pass l r
  right : (A.table (scale A.v r)).Pass l r

theorem Cell.bound {A : Spatial} {l r s : ℝ} (h : A.Cell l r)
    (hl : l ≤ s^2) (hr : s^2 ≤ r) (x y z o : ℝ) :
    0 ≤ A.cost s x y z + scale A.v (s^2)*A.slope s x y z + A.D*o^2 := by
  have hl' := h.left.nonneg hl hr x y z
  have hr' := h.right.nonneg hl hr x y z
  rw [evaluation] at hl' hr'
  exact add_nonneg (line_nonneg (scale_mono hl (by linarith [h.domain]))
    (scale_mono hr h.domain) hl' hr') (mul_nonneg h.positive (sq_nonneg o))

theorem weight {v s : ℝ} (h : v^2+s^2 ≤ 4/25) :
    0 ≤ scale v (s^2)*(v^2+s^2)/(4/25) ∧
    scale v (s^2)*(v^2+s^2)/(4/25) ≤ 1 := by
  have hp : 0 < 1-v^2-s^2 := by linarith
  unfold scale
  constructor
  · positivity
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<4/25),div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith

theorem weight_eq {v s : ℝ} (h : v^2+s^2 ≤ 4/25) :
    let a := scale v (s^2)*(v^2+s^2)/(4/25)
    1/(1-v^2-s^2) = (1-a)*1+a*(25/21) := by
  have hp : 0 < 1-v^2-s^2 := by linarith
  dsimp [scale]
  field_simp
  ring

theorem tangent_cap {w v s r : ℝ} (h : w^2 = v^2+s^2)
    (hr : s^2 ≤ r) : 4/5-5/4*(v^2+r) ≤ 1-w := by
  nlinarith only [h,hr,sq_nonneg (5*w-2)]

/-- Infimizing over the scores preserves the lower chord of
the two endpoint quadratic forms. -/
theorem endpoint {v s a b d e : ℝ} (h : v^2+s^2 ≤ 4/25)
    (h₀ : d ≤ a+1*b) (h₁ : e ≤ a+25/21*b) :
    let q := scale v (s^2)*(v^2+s^2)/(4/25)
    d+q*(e-d) ≤ a+1/(1-v^2-s^2)*b := by
  obtain ⟨hl,hr⟩ := weight h
  dsimp only
  rw [weight_eq h]
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left h₁ hl]

theorem lower_slopes {k k' l l' t y x a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : k' = k+a+b) (hl : l' = l+t*(a-b)) :
    k*(y^2+(t*x)^2)+2*l*y*x ≤ k'*(y^2+(t*x)^2)+2*l'*y*x := by
  rw [hk,hl]
  linarith only [mul_nonneg ha (sq_nonneg (y+t*x)),mul_nonneg hb (sq_nonneg (y-t*x))]

end Spatial
end CQC.Twin
