import Cloning.Cyclic
import Mathlib.Tactic.Positivity

/-!
# Agreement of the two mixed parities

These lemmas cover the reflection calculation, comparison of the two
splits, interference estimates and final scalar bounds. The passage
from local channels to the hypotheses is given in the paper.
-/
namespace Cloning.Parity
noncomputable section
open scoped RealInnerProductSpace

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cosine (A B : E →ₗ[ℝ] E) (x : E) : E := (2 : ℝ)⁻¹ • (A (B x) + B (A x))

theorem commuteLeft (A B : E →ₗ[ℝ] E) (h : ∀ x, A (A x) = x) (x : E) :
    A (cosine A B x) = cosine A B (A x) := by
  simp only [cosine, map_smul, map_add, h, add_comm]

theorem commuteRight (A B : E →ₗ[ℝ] E) (h : ∀ x, B (B x) = x) (x : E) :
    B (cosine A B x) = cosine A B (B x) := by
  simp only [cosine, map_smul, map_add, h, add_comm]

theorem cosineBound (A B : E →ₗ[ℝ] E) (h : ∀ x, ‖A x‖ = ‖x‖) (k : ∀ x, ‖B x‖ = ‖x‖)
    (x : E) : ‖cosine A B x‖ ≤ ‖x‖ := by
  rw [cosine, norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hx := norm_add_le (A (B x)) (B (A x))
  rw [h, k, k, h] at hx
  linarith

/-- On an eigenspace of one readout, the other readout has the same
compressed form as the anticommutator, up to the eigenvalue. -/
theorem compression (A B : E →ₗ[ℝ] E) (h : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    {x y : E} {a : ℝ} (hx : A x = a • x) (hy : A y = a • y) :
    ⟪x, cosine A B y⟫ = a * ⟪x, B y⟫ := by
  rw [cosine, real_inner_smul_right, inner_add_right, ← h x, hx, hy, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem splitCross (P : E →ₗ[ℝ] E) (h : ∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫)
    (x y : E) : ⟪x,y⟫ = ⟪x,P y⟫ + ⟪y,x-P x⟫ := by
  rw [inner_sub_right, real_inner_comm x y, real_inner_comm (P x) y, h x y]
  ring

theorem cancelBound {x y z : E} {a b : ℝ} (hu : ⟪z,y⟫ = 0)
    (ha : ‖x-z‖ ≤ a) (hb : ‖y‖ ≤ b) : |⟪x,y⟫| ≤ a*b := by
  have hx : ⟪x-z,y⟫ = ⟪x,y⟫ := by rw [inner_sub_left,hu,sub_zero]
  rw [← hx]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem twoSigns (a b c d : E) :
    ‖(a+c)+(b+d)‖^2 - (‖a+b‖^2+‖c+d‖^2) =
    4*(⟪a,c⟫+⟪b,d⟫)-2*⟪a-b,c-d⟫ := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right]
  rw [real_inner_comm c a, real_inner_comm d b, real_inner_comm c b,
    real_inner_comm d a]
  ring

theorem smallMean (u v : E) (h : ⟪u,v⟫ = 0) : ‖u+v‖^2 = ‖u‖^2+‖v‖^2 := by
  rw [norm_add_sq_real,h]
  ring
end Geometry

def orient (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem angleLoss {x : ℝ} (l : -1 ≤ x) (u : x ≤ 1) (a : ℝ) (ha : a=1 ∨ a= -1) :
    0 ≤ 1 - a*x ∧ 1-a*orient x ≤ 2*(1-a*x) := by
  rcases ha with rfl | rfl <;> unfold orient <;> split <;> constructor <;> linarith

/-- Sum the losses of selecting Alice's sign and of selecting Bob's sign. -/
theorem signChoice {u v : ℝ} (u₀ : -1 ≤ u) (u₁ : u ≤ 1)
    (v₀ : -1 ≤ v) (v₁ : v ≤ 1) :
    4 - (orient u + orient v)*(u+v) ≤ 4*(1-u*v) := by
  unfold orient
  split <;> rename_i a <;> split <;> rename_i b
  · nlinarith only [mul_nonneg a (sub_nonneg.mpr v₁),mul_nonneg b (sub_nonneg.mpr u₁)]
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos a (le_of_not_ge b)]
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge a) b]
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge a)
      (show 0 ≤ 1+v by linarith), mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge b)
      (show 0 ≤ 1+u by linarith)]

theorem globalChoice {u v d : ℝ} (h : u+v ≤ 4*d) : u ≤ 2*d ∨ v ≤ 2*d := by
  by_cases k : u ≤ 2*d
  · exact Or.inl k
  · exact Or.inr (by linarith)

theorem betterBit {a b u : ℝ} (ha : 2*u ≤ a) (hb : 2*u ≤ b) : 4*u ≤ a+b := by
  linarith

theorem squaredErrors {a b u v : ℝ} (ha : a^2 ≤ u/4) (hb : b^2 ≤ v/4) :
    (a+b)^2 ≤ (u+v)/2 := by
  linarith [sq_nonneg (a-b)]

theorem csPair (x y u v : ℝ) :
    (x*u+y*v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  linarith [sq_nonneg (x*v-y*u)]

theorem combineLoss {a b d : ℝ} (h : a^2+b^2 ≤ 4*d) :
    (a+b)^2 ≤ 8*d := by
  linarith [sq_nonneg (a-b)]

theorem mixedChange {b h w e d u : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (he : 0 ≤ e) (hu : 0 ≤ u) (hw' : w^2 ≤ 4*d) (he' : e^2 ≤ 2*d)
    (hd : d = u^2) :
    2*((1+b)*h+e)*w ≤ 4*(1+b)*h*u+6*d := by
  have hw₀ : w ≤ 2*u := by nlinarith only [hw', hd, hu]
  have he₀ : 2*e ≤ 3*u := by nlinarith only [he, he', hd, hu, sq_nonneg u]
  have h₀ := mul_le_mul_of_nonneg_left hw₀ (show 0 ≤ (1+b)*h+e by positivity)
  have h₁ := mul_le_mul_of_nonneg_right he₀ hu
  linarith only [hd, h₀, h₁]

theorem endpointChange {a b u z h : ℝ} (hh : 0 ≤ h)
    (ha : a ≤ 2*u) (hab : a+b ≤ (2*Real.sqrt 2)*u)
    (hz : z ≤ 8*h*a + 8*Real.sqrt 2*h*(a+b)) : z ≤ 48*h*u := by
  have h₁ := mul_le_mul_of_nonneg_left ha hh
  have h₂ := mul_le_mul_of_nonneg_left hab (show 0 ≤ Real.sqrt 2*h by positivity)
  have h₃ : (Real.sqrt 2)^2 * (h*u) = 2 * (h*u) := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [h₁,h₂,h₃,hz]

theorem addChanges {h u b g d m a z E : ℝ} (hg : 0 ≤ g)
    (hm : m ≤ -(h^2)/10400 + 24*b*h*u + 21*b*d)
    (ha : a ≤ 4*(1+b)*h*u+6*d) (hz : z ≤ 48*h*u)
    (hE : E ≤ m+a+g/4*z) :
    E ≤ -(h^2)/10400 + 24*b*h*u + 21*b*d +
        4*(1+b)*h*u + 6*d + 12*g*h*u := by
  linarith only [hm,ha,mul_le_mul_of_nonneg_left hz hg,hE]

theorem parityBound {h d u b g E : ℝ} (hd : d = u^2)
    (h₀ : E ≤ -(h^2)/10400 + 24*b*h*u + 21*b*d +
        4*(1+b)*h*u + 6*d + 12*g*h*u) :
    E ≤ (2600*(28*b+4+12*g)^2+21*b+6)*d := by
  rw [hd] at h₀ ⊢
  linarith only [h₀,sq_nonneg (h-5200*(28*b+4+12*g)*u)]

theorem uniformBound {b g d E : ℝ} (hb : 0 ≤ b) (bb : b ≤ 13/5)
    (hg : 0 ≤ g) (bg : g ≤ 1) (hd : 0 ≤ d)
    (h₀ : E ≤ (2600*(28*b+4+12*g)^2+21*b+6)*d) :
    E ≤ 21000000*d := by
  have h : 0 ≤ 28*b+4+12*g := by linarith
  have h' : 28*b+4+12*g ≤ 89 := by linarith
  have h'' : (28*b+4+12*g)^2 ≤ 89^2 := by nlinarith only [h, h']
  exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith only [h'',bb]) hd)

theorem atZero {N W w C : ℝ} (hN : 0 < N) (h : 4*N*(W-w) ≤ C*0) : W ≤ w := by
  have hp : 0 < 4*N := by positivity
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by simpa using h) hp)

theorem mixedShare {a m s : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hs : 5197/1000 ≤ s)
    (h₁ : (s-1)^2*a ≤ 16*m) (h₂ : (s-2)^2*m ≤ 16*a) :
    524/1000*(a+m) < m ∧ m < 611/1000*(a+m) := by
  have e : (5197/1000-1 : ℝ)^2 ≤ (s-1)^2 := by nlinarith
  have f : (5197/1000-2 : ℝ)^2 ≤ (s-2)^2 := by nlinarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_right e ha.le,h₁,ha]
  · linarith only [mul_le_mul_of_nonneg_right f hm.le,h₂,hm]

theorem bitScore {p d w : ℝ} (hd : 0 ≤ d) (hw : w < 611/1000)
    (hp : 16*p-4 ≤ (51972456640*(1-w)+51972456728*w)/10^10 - 107107959/10^10*d) :
    p < 57482785434/10^11 := by
  linarith

theorem defectCeiling {p d w : ℝ} (hw : 524/1000 < w)
    (ht : 5197042/1000000 ≤ 16*p-4)
    (hp : 16*p-4 ≤ 51972456728/10^10 - 107107959/10^10*d) :
    d < 4*w*(91/10000) := by
  linarith

end
end Cloning.Parity
