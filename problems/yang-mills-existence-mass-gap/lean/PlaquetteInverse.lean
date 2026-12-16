import Mathlib.Algebra.Group.Center
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-! Noncommutative cube and stabilizer identities for "Inverting based
plaquettes on four-dimensional Wilson lattices". The model here is an
arbitrary abstract group. No almost-sure regularity, probability law,
or differentiability hypothesis is added to the logic. -/

namespace PlaquetteInverse

variable {G : Type*} [Group G]

/-- A ratio of consecutive parallel transports cancels all intermediate paths. -/
theorem cube_paths (a b c d e f : G) :
    (a * b⁻¹) * (b * c⁻¹) * (c * d⁻¹) =
      (a * e⁻¹) * (e * f⁻¹) * (f * d⁻¹) := by
  group

theorem third_face (a b c : G) :
    (a*b⁻¹) * (b*c⁻¹) = a*c⁻¹ := by
  group

/-- Cancelling the unobserved original star in a competitor's cube. -/
theorem relative_cube (u v w A B C p q r a b c : G) :
    ((u*A)*a*(u*A)⁻¹) * (u*q*w⁻¹) * ((w*C)*c*(w*C)⁻¹) =
      (u*p*v⁻¹) * ((v*B)*b*(v*B)⁻¹) * (v*r*w⁻¹) ↔
    (A*a*A⁻¹) * q * (C*c*C⁻¹) = p * (B*b*B⁻¹) * r := by
  have l : ((u*A)*a*(u*A)⁻¹) * (u*q*w⁻¹) * ((w*C)*c*(w*C)⁻¹) =
      u*((A*a*A⁻¹) * q * (C*c*C⁻¹))*w⁻¹ := by group
  have h : (u*p*v⁻¹) * ((v*B)*b*(v*B)⁻¹) * (v*r*w⁻¹) =
      u*(p * (B*b*B⁻¹) * r)*w⁻¹ := by group
  rw [l,h,mul_left_inj,mul_right_inj]

theorem edge_change (g h a b : G) :
    (g*a) * (h*b)⁻¹ = g * (a*b⁻¹) * h⁻¹ := by
  group

/-- Independent conjugations on a triangle force a central edge. -/
theorem triangle_center (a b c : G)
    (h : ∀ g : G, (g*a*g⁻¹)*b*c = 1) : ∀ g : G, g*a = a*g := by
  intro g
  have h₁ : g*a*g⁻¹ = a := by
    have he : (g*a*g⁻¹)*b*c = (1*a*1⁻¹)*b*c := (h g).trans (h 1).symm
    simpa using he
  calc
    g*a = (g*a*g⁻¹)*g := by group
    _ = _ := by rw [h₁]

/-- A central relative edge cochain with zero triangle product is exact.
Here i0 is the chosen root of the complete graph. -/
theorem edge_exact {I : Type*} (z : I → I → G) (i0 : I)
    (h : ∀ i j, z i j * z j i0 = z i i0) :
    ∀ i j, z i j = z i i0 * (z j i0)⁻¹ := by
  intro i j
  exact (eq_mul_inv_iff_mul_eq).2 (h i j)

theorem corrected_stabilizer (g h a b r s : G)
    (hr : ∀ x : G, x*r = r*x) (hs : ∀ x : G, x*s = s*x) :
    a*(g*(r*s⁻¹)*h⁻¹)*b⁻¹ = (a*r)*(g*h⁻¹)*(b*s)⁻¹ := by
  have hi : s⁻¹*h⁻¹ = h⁻¹*s⁻¹ := by
    rw [← mul_inv_rev, ← mul_inv_rev, hs h]
  calc
    _ = a*((g*r)*(s⁻¹*h⁻¹))*b⁻¹ := by group
    _ = _ := by rw [hr g, hi]; group

theorem central_cancellation (a r : G)
    (hs : ∀ g : G, g*(a*r) = (a*r)*g)
    (hr : ∀ g : G, g*r = r*g) :
    ∀ g : G, g*a = a*g := by
  intro g
  apply mul_right_cancel (b := r)
  rw [mul_assoc, hs g, mul_assoc, ← hr g, mul_assoc]

theorem noise_bound {κ d err distΔ : ℝ} (hκ : 0 < κ)
    (hn : κ*d ≤ distΔ) (hm : distΔ ≤ err+err) :
    d ≤ (2*err)/κ := by
  apply (le_div_iff₀ hκ).2
  linarith

theorem flux_entropy {x k : ℝ} (q : 0 ≤ k)
    (hcard : x*x ≤ k^6) : x ≤ k^3 := by
  have hp : 0 ≤ k^3 := pow_nonneg q 3
  by_contra! he
  nlinarith [mul_pos (sub_pos.mpr he) (show 0 < x+k^3 by linarith)]

#print axioms cube_paths
#print axioms third_face
#print axioms relative_cube
#print axioms edge_change
#print axioms triangle_center
#print axioms edge_exact
#print axioms corrected_stabilizer
#print axioms central_cancellation
#print axioms noise_bound
#print axioms flux_entropy

end PlaquetteInverse
