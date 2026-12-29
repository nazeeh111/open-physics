import Q733.GramAxes
import Mathlib.Tactic.LinearCombination

/-!
Scalar inequalities in the lower bound for two-site Pauli correlations.
The finite Fourier identity, the matrix-to-scalar reductions and the
incidence counts are inputs. All arguments include vanishing weights.
-/
namespace Q733.Correlation
noncomputable section
open Finset
set_option maxHeartbeats 1200000

/-- The two counts of the off-diagonal terms in the symmetrized
one-site times two-site tensor. -/
theorem cross_count {a b e m : ℝ} (h₁ : m ≤ 2 * (a*b-e))
    (h₂ : m ≤ 5*e) : a*b-e+m ≤ 15/7 * a*b := by
  linarith only [h₁,h₂]

theorem cross_square {a b g e m u : ℝ} (hg : 0 ≤ g)
    (h₁ : m ≤ 2 * (a*b-e)) (h₂ : m ≤ 5*e)
    (h : u^2 ≤ g*(a*b-e+m)) : 7*u^2 ≤ 15*a*b*g := by
  linarith only [h,mul_le_mul_of_nonneg_left (cross_count h₁ h₂) hg]

/-- Two forms of the arithmetic-geometric mean estimate on the
ordered cross terms of the replacement sum. -/
theorem regroup (p q s t : ℝ) :
    2*p*q*s*t ≤ (p*s)^2+(q*t)^2 ∧
    2*p*q*s*t ≤ (p*t)^2+(q*s)^2 := by
  constructor
  · linarith only [sq_nonneg (p*s-q*t)]
  · linarith only [sq_nonneg (p*t-q*s)]

theorem incidence_count {v p q l₀ l₁ l₂ : ℝ}
    (h₀ : v ≤ 6*l₀) (h₁ : v ≤ 3*l₁)
    (hp : p = l₁+v) (hq : q ≤ 2*l₂) :
    3*(p+q) ≤ 8*(l₀+l₁+l₂)-2*l₂ := by
  linarith only [h₀,h₁,hp,hq]

theorem jordan_count {b g j v p q l₀ l₁ l₂ : ℝ} (hg : 0 ≤ g)
    (partition : l₀+l₁+l₂ = b*g)
    (h₀ : v ≤ 6*l₀) (h₁ : v ≤ 3*l₁)
    (hp : p = l₁+v) (hq : q ≤ 2*l₂)
    (cs : j^2 ≤ 3*g*(p+q)) :
    j^2 + 2*g*l₂ ≤ 8*b*g^2 := by
  have h := incidence_count h₀ h₁ hp hq
  rw [partition] at h
  linarith only [cs,mul_le_mul_of_nonneg_left h hg]

theorem lorentz_add {a b r s c h d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : r^2+c^2 ≤ a^2) (h₂ : s^2+d^2 ≤ b^2)
    (inner : h ≤ c*d) :
    (r+s)^2+(c^2+d^2+2*h) ≤ (a+b)^2 := by
  have e : r*s+c*d ≤ a*b := by
    by_contra! he
    have f := mul_pos (sub_pos.mpr he)
      (show 0 < r*s+c*d+a*b by linarith only [he,mul_nonneg ha hb])
    have g := mul_le_mul h₁ h₂ (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    linarith only [g, f, sq_nonneg (r*d-c*s)]
  linarith only [h₁,h₂,inner,e]

/-- Two-dimensional Cauchy before summing over the incidences. -/
theorem combine_terms (r s p q : ℝ) (h : r^2+s^2 = 1) :
    (r*p+s*q)^2 ≤ p^2+q^2 := by
  have h' := congrArg (fun x : ℝ => x*(p^2+q^2)) h
  dsimp at h'
  linarith only [h',sq_nonneg (r*q-s*p)]

theorem global_cs {ι : Type*} (v p q r s : ι → ℝ) [Fintype ι]
    (h : ∀ i, (r i)^2 + (s i)^2 = 1) :
    (∑ i, v i*(r i*p i+s i*q i))^2 ≤
      (∑ i, (v i)^2)*((∑ i, (p i)^2) + ∑ i, (q i)^2) := by
  apply (sum_mul_sq_le_sq_mul_sq univ v (fun i => r i*p i+s i*q i)).trans
  rw [← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => combine_terms _ _ _ _ (h i))
    (sum_nonneg fun _ _ => sq_nonneg _)

/-- A seven-vertex weighted graph. The two estimates come from
Cauchy on the five terms and on the two truncated rows. -/
theorem triangle_energy {e r s p : ℝ}
    (h₁ : p ≤ (5/2)*(r-2*s)) (h₂ : p ≤ 2*e^2-3/2*r+s) :
    p ≤ (5/4)*(e^2-s) := by linarith only [h₁,h₂]

theorem graph_triangle {w y p r s : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s)
    (h₁ : p ≤ (5/2)*(r-2*s)) (h₂ : p ≤ 2*(y^2)^2-3/2*r+s)
    (h : (3*w)^2 ≤ y^2*p) : w ≤ 3/8*y^3 := by
  have bound := triangle_energy h₁ h₂
  have h' : w^2 ≤ (3/8*y^3)^2 := by
    linarith only [h,mul_le_mul_of_nonneg_left bound (sq_nonneg y),
      mul_nonneg (sq_nonneg y) hs,sq_nonneg (y^3)]
  by_contra! fail
  have pos : 0 ≤ 3/8*y^3 := mul_nonneg (by norm_num) (pow_nonneg hy _)
  linarith only [h',mul_pos (sub_pos.mpr fail)
    (show 0 < w+3/8*y^3 by linarith only [fail,pos])]

theorem layer_norm (x y z : ℝ) :
    (x^2+2/3*y*z)^2+(y^2+2/3*x*z)^2+(z^2+2/3*x*y)^2 ≤
    (x^2+y^2+z^2)^2 := by
  linarith only [sq_nonneg (x*y-x*z),sq_nonneg (x*y-y*z),sq_nonneg (x*z-y*z),
    sq_nonneg (x*y),sq_nonneg (y*z),sq_nonneg (x*z)]

theorem layer_cs (a b c d e f : ℝ) :
    (a*d+b*e+c*f)^2 ≤ (a^2+b^2+c^2)*(d^2+e^2+f^2) := by
  linarith only [sq_nonneg (a*e-b*d), sq_nonneg (a*f-c*d), sq_nonneg (b*f-c*e)]

theorem combine_layers {x y z t : ℝ} (ht : 0 ≤ t) (h : x^2+y^2+z^2=t^2) :
    x^3+y^3+z^3+2*x*y*z ≤ t^3 := by
  have q := layer_cs x y z (x^2+2/3*y*z) (y^2+2/3*x*z) (z^2+2/3*x*y)
  have v := layer_norm x y z
  rw [h] at v q
  have e : (x^3+y^3+z^3+2*x*y*z)^2 ≤ (t^3)^2 := by
    linarith only [q,mul_le_mul_of_nonneg_left v (sq_nonneg t)]
  by_contra! h'
  have s : 0 < x^3+y^3+z^3+2*x*y*z+t^3 := by
    linarith only [h',pow_nonneg ht 3]
  linarith only [e,mul_pos (sub_pos.mpr h') s]

theorem mixed_test {x y z w d b t v : ℝ}
    (hv : 0 ≤ v) (hb : x^2+y^2+z^2=v^2) (equal : b = v^2)
    (limit : v ≤ t) (hw : w ≤ 3/8*(x^3+y^3+z^3)) (hd : d ≤ x*y*z) :
    0 ≤ 3*t*b-8*w-6*d := by
  linarith only [hw,hd,combine_layers hv hb,
    mul_le_mul_of_nonneg_right limit (sq_nonneg v),congrArg (fun y => t*y) equal]

theorem two_by_two {A C u : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (disc : u^2 ≤ A*C) (p q : ℝ) :
    0 ≤ A*p^2 + 2*u*p*q + C*q^2 := by
  by_contra! bad
  have h := mul_pos (show 0 < -(2*u*p*q) - (A*p^2+C*q^2) by linarith only [bad])
    (show 0 < -(2*u*p*q) + (A*p^2+C*q^2) by
      linarith only [bad,mul_nonneg ha (sq_nonneg p),mul_nonneg hc (sq_nonneg q)])
  linarith only [h,mul_le_mul_of_nonneg_right disc (sq_nonneg (p*q)),
    sq_nonneg (A*p^2-C*q^2)]

theorem product_test {a b g t u : ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ g) (ht : 0 ≤ t) (hb : b ≤ t^2)
    (hu : 7*u^2 ≤ 15*a*b*g) (p q : ℝ) :
    0 ≤ t*(15*t*a*p^2+14*u*p*q+7*t*g*q^2) := by
  have h : (7*u)^2 ≤ 15*t*a*(7*t*g) := by
    linarith only [hu,mul_le_mul_of_nonneg_left hb (mul_nonneg ha hg)]
  have h' := two_by_two (A := 15*t*a) (C := 7*t*g)
    (mul_nonneg (mul_nonneg (by norm_num) ht) ha)
    (mul_nonneg (mul_nonneg (by norm_num) ht) hg) h p q
  exact mul_nonneg ht (by linarith only [h'])

theorem jordan_test {b g j t : ℝ}
    (hg : 0 ≤ g) (ht : 0 ≤ t) (hb : b ≤ t^2) (hj : j^2 ≤ 8*b*g^2) :
    0 ≤ t*(17*t*g-6*j) := by
  apply mul_nonneg ht
  by_contra! h
  have s : 0 < 6*j+17*t*g := by linarith only [h,mul_nonneg ht hg]
  linarith only [hj,mul_le_mul_of_nonneg_right hb (sq_nonneg g),sq_nonneg (t*g),
    mul_pos (show 0 < 6*j-17*t*g by linarith only [h]) s]

theorem positive_sum {ι : Type*} [Fintype ι] (c q : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hq : ∀ i, 0 ≤ q i) :
    0 ≤ ∑ i, c i*q i := sum_nonneg fun i _ => mul_nonneg (hc i) (hq i)

/-- Inserting this parameter treats vanishing pair weight directly. -/
theorem parameter {a : ℝ} (ha : 0 ≤ a) (hu : 5*a ≤ 1) :
    0 ≤ (10000/3333)*a ∧ (10000/3333)*a ≤ 1 := by
  constructor <;> linarith only [ha,hu]

theorem cancellation {a b c d e : ℝ} (hc : 0 < c)
    (he : 3333*d = 10000*(c+e))
    (h : 0 ≤ c*b - d*(10000/3333*a)*a + e*(10000/3333*a)^2) :
    (10000/3333*a)^2 ≤ b := by
  have q := congrArg (fun z : ℝ => z*a^2) he
  dsimp at q
  apply le_of_mul_le_mul_left _ hc
  linarith only [h,q]

theorem lower_bound {a b c d e : ℝ} (ha : 0 ≤ a) (hu : 5*a ≤ 1)
    (hc : 0 < c) (he : 3333*d = 10000*(c+e))
    (cert : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → b ≤ t^2 →
      0 ≤ c*b - d*t*a + e*t^2) :
    (10000/3333*a)^2 ≤ b := by
  by_cases h : b ≤ (10000/3333*a)^2
  · obtain ⟨l,r⟩ := parameter ha hu
    exact cancellation hc he (cert _ l r h)
  · exact (not_le.mp h).le

/-- The scalar tests used by the integer certificate at a fixed parameter.
The two Gram families are required separately in the external identity. -/
def Tests (a b g u j w z t : ℝ) : Prop :=
  (∀ p q : ℝ, 0 ≤ t*(15*t*a*p^2+14*u*p*q+7*t*g*q^2)) ∧
  (0 ≤ t*(17*t*g-6*j)) ∧
  (0 ≤ 3*t*b-8*w-6*z) ∧ (0 ≤ 3*t*b-8*w+6*z)

theorem tests_hold {a b g u j w z x y r v t : ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hv : 0 ≤ v) (eq : b = v^2)
    (hu : 7*u^2 ≤ 15*a*b*g) (hj : j^2 ≤ 8*b*g^2)
    (hl : x^2+y^2+r^2 = v^2) (hw : w ≤ 3/8*(x^3+y^3+r^3))
    (hz : z ≤ x*y*r) (hn : -z ≤ x*y*r) (ht : 0 ≤ t) (hb : b ≤ t^2) :
    Tests a b g u j w z t := by
  have hvt : v ≤ t := by
    by_contra! f
    linarith only [mul_pos (sub_pos.mpr f) (show 0 < v+t by linarith only [ht,f]),hb,eq]
  refine ⟨product_test ha hg ht hb hu, jordan_test hg ht hb hj,
    mixed_test hv hl eq hvt hw hz, ?_⟩
  linarith only [mixed_test hv hl eq hvt hw hn]

/-- The scalar inference from the compressed matrix coefficients.
The identity supplied by the exact Fourier calculation is explicit in cert. -/
theorem from_moments {a b g u j w z x y r v c d e : ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hv : 0 ≤ v) (eq : b = v^2)
    (simplex : 5*a ≤ 1) (hu : 7*u^2 ≤ 15*a*b*g) (hj : j^2 ≤ 8*b*g^2)
    (hl : x^2+y^2+r^2 = v^2) (hw : w ≤ 3/8*(x^3+y^3+r^3))
    (hz : z ≤ x*y*r) (hn : -z ≤ x*y*r)
    (hc : 0 < c) (he : 3333*d = 10000*(c+e))
    (cert : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tests a b g u j w z t →
      0 ≤ c*b - d*t*a + e*t^2) :
    (10000/3333*a)^2 ≤ b := by
  apply lower_bound ha simplex hc he
  intro t ht hcap hb
  exact cert t ht hcap (tests_hold ha hg hv eq hu hj hl hw hz hn ht hb)

theorem strict_gap {a b : ℝ} (ha : 0 < a)
    (h : (10000/3333*a)^2 ≤ b) : 9*a^2 < b := by
  linarith only [sq_pos_of_pos ha,h]

theorem product_mass (p : Fin 7 → ℝ) {a b : ℝ} (h : ∑ i, p i = a)
    (hb : 2*b = a^2 - ∑ i, (p i)^2) : b ≤ 3/7*a^2 := by
  linarith only [hb,Q733.GramAxes.seven_mass p a h]

theorem product_implies_pure {a b : ℝ} (h : (10000/3333*a)^2 ≤ b)
    (p : b ≤ 3/7*a^2) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    by_contra h'
    linarith only [h,p,sq_pos_of_ne_zero h']
  rw [ha] at h p
  exact ⟨ha,by linarith only [h,p]⟩

end
end Q733.Correlation
