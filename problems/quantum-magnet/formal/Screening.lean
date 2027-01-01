import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Selected proof kernels for thermal screening. The translation-module model,
its finite-volume interpretation, and analytic channel estimates are external.
No model-specific postulates are introduced. All hypotheses are explicit.
-/
open LinearMap
namespace Screening

section Lift
variable {R : Type*} [CommRing R]
  {E F G H K : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
  [AddCommGroup K] [Module R K]

/-- Factor a map from a projective through a map whose image contains its image. -/
theorem liftInto [Module.Projective R E] (d : G →ₗ[R] F) (b : E →ₗ[R] F)
    (h : ∀ x, b x ∈ range d) :
    ∃ t : E →ₗ[R] G, ∀ x, d (t x) = b x := by
  have hs : Function.Surjective d.rangeRestrict := by
    rw [← range_eq_top, range_rangeRestrict]
  obtain ⟨t, ht⟩ := Module.projective_lifting_property
    d.rangeRestrict (b.codRestrict (range d) h) hs
  refine ⟨t, fun x => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun ht x)

/-- For the map from the reversed dual complex to Q, a torsion source
cokernel and torsion-free target cokernel force a null homotopy through
degree one. Regular denominators may be restricted to elements outside the
minimal primes of the modulus. These identities survive every scalar extension. -/
theorem homotopy [Module.Projective R E] [Module.Projective R H]
    (s : H →ₗ[R] E) (d : G →ₗ[R] F) (e : K →ₗ[R] G)
    (b₀ : E →ₗ[R] F) (b₁ : H →ₗ[R] G)
    (comm : ∀ x, d (b₁ x) = b₀ (s x))
    (regular : R → Prop)
    (torsion : ∀ x, ∃ r : R, regular r ∧ r • x ∈ range s)
    (saturated : ∀ (r : R) (y : F), regular r → r • y ∈ range d → y ∈ range d)
    (exactness : ∀ y, d y = 0 → y ∈ range e) :
    ∃ (u : E →ₗ[R] G) (v : H →ₗ[R] K),
      (∀ x, d (u x) = b₀ x) ∧ (∀ y, b₁ y = u (s y) + e (v y)) := by
  have h0 : ∀ x, b₀ x ∈ range d := by
    intro x
    obtain ⟨r, hr, t, ht⟩ := torsion x
    apply saturated r _ hr
    refine ⟨b₁ t, ?_⟩
    rw [comm, ht, map_smul]
  obtain ⟨u, hu⟩ := liftInto d b₀ h0
  have h1 : ∀ x, (b₁ - u.comp s) x ∈ range e := by
    intro x
    apply exactness
    rw [sub_apply, comp_apply, map_sub, comm, hu, sub_self]
  obtain ⟨v, hv⟩ := liftInto e (b₁ - u.comp s) h1
  refine ⟨u, v, hu, fun y => ?_⟩
  rw [hv, sub_apply, comp_apply]
  abel

end Lift

section Orthogonal
variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

/-- If f followed backwards through the symplectic inverse and then forwards
vanishes, ker f contains its symplectic perpendicular. -/
theorem coisotropic (f : V →ₗ[k] W) (pairing : V ≃ₗ[k] Module.Dual k V)
    (vanish : ∀ w : Module.Dual k W, f (pairing.symm (f.dualMap w)) = 0)
    (x : V) (orth : ∀ y, f y = 0 → pairing x y = 0) : f x = 0 := by
  have h : pairing x ∈ range f.dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun y hy => orth y (mem_ker.mp hy)
  obtain ⟨w, hw⟩ := h
  simpa only [hw, LinearEquiv.symm_apply_apply] using vanish w

end Orthogonal

section Characters
variable {A B T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]

/-- Pullback of a commutator character. Only the characters on the image
are needed here. Extension to rational dual representatives and the
projective resolution producing lifts are separate steps in the paper. -/
theorem characterKernel (f : A →+ B) (pair : A →+ A →+ T)
    (perfect : Function.Injective pair)
    (lift : ∀ φ : f.range →+ T, ∃ y, f y = 0 ∧ ∀ z, pair y z = φ (f.rangeRestrict z))
    (x : A) (orth : ∀ y, f y = 0 → pair x y = 0) : f x = 0 := by
  have sur : Function.Surjective f.rangeRestrict := by
    rintro ⟨y, w, rfl⟩
    exact ⟨w, rfl⟩
  obtain ⟨g,hg⟩ := sur.hasRightInverse
  have same : ∀ u v, f.rangeRestrict u = f.rangeRestrict v → pair x u = pair x v := by
    intro u v h
    have hh : f u = f v := congrArg Subtype.val h
    have h' := orth (u-v) (by rw [map_sub, hh, sub_self])
    rw [map_sub, sub_eq_zero] at h'
    exact h'
  let φ : f.range →+ T :=
    { toFun := fun y => pair x (g y)
      map_zero' := by
        change pair x (g 0) = 0
        rw [same (g 0) 0 (by rw [hg 0, map_zero]), map_zero]
      map_add' := by
        intro u v
        change pair x (g (u + v)) = pair x (g u) + pair x (g v)
        rw [← map_add]
        apply same
        rw [map_add, hg, hg, hg] }
  obtain ⟨y, hy, hφ⟩ := lift φ
  have hxy : y = x := by
    apply perfect
    apply AddMonoidHom.ext
    intro z
    rw [hφ]
    exact same _ _ (hg _)
  rwa [← hxy]

end Characters

section ThermalEdge
/-- Two orientations of an unmatched frequency pair pay one fourth
of the double-counted squared difference. The real and imaginary parts
of matrix entries can be summed independently. -/
theorem twoOrientations (x y : ℝ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ((x-y)^2 + (y-x)^2)/4 ≤ (p*x^2 + y^2) + (q*y^2 + x^2) := by
  nlinarith only [sq_nonneg (x+y), mul_nonneg hp (sq_nonneg x), mul_nonneg hq (sq_nonneg y)]

/-- A cheap microscopic axis exists under the incident-budget convention. -/
theorem cheap {a b c J : ℝ} (bound : a+b+c ≤ 2*J) :
    a ≤ 2*J/3 ∨ b ≤ 2*J/3 ∨ c ≤ 2*J/3 := by
  by_cases u : a ≤ 2*J/3
  · exact Or.inl u
  by_cases v : b ≤ 2*J/3
  · exact Or.inr (Or.inl v)
  exact Or.inr (Or.inr (by linarith))

end ThermalEdge

section Cut
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
/-- A signed cut is an involution over any abelian group, even at p=2. -/
def signCut (P : G →+ G) (t : G) := t - (P t + P t)

theorem involution (P : G →+ G) (idem : ∀ t, P (P t) = P t) (t : G) :
    signCut P (signCut P t) = t := by
  simp only [signCut, map_sub, map_add, idem]
  abel

/-- The two mid-sweep profiles identify both old endpoints uniquely. -/
theorem swapInjective (P : G →+ G) (idem : ∀ t, P (P t) = P t)
    (D : G →+ H) (inj : Function.Injective D) (r m : H) :
    Function.Injective (fun pair : H × G =>
      (pair.1 + m + D (P pair.2), pair.1 + r + D pair.2 - m - D (P pair.2))) := by
  rintro ⟨v,t⟩ ⟨w,u⟩ heq
  obtain ⟨a,b⟩ := Prod.mk.inj heq
  change v + m + D (P t) = w + m + D (P u) at a
  change v + r + D t - m - D (P t) = w + r + D u - m - D (P u) at b
  have h : signCut P t = signCut P u := by
    apply inj
    simp only [signCut, map_sub, map_add]
    have diff := congrArg₂ (fun x y : H => x - y) b a
    dsimp at diff
    calc
      _ = (v + r + D t - m - D (P t) - (v + m + D (P t))) - r + (m + m) := by abel
      _ = _ := by rw [diff]; abel
  have htu := congrArg (signCut P) h
  rw [involution P idem, involution P idem] at htu
  subst u
  have hvw := add_right_cancel (add_right_cancel a)
  exact Prod.ext hvw rfl

/-- With a kernel, the complement determines the signed cut parameter
up to exactly the kernel ambiguity. Restricting a fiber to a fixed value
of D after the involution preserves cardinality by this explicit equivalence. -/
def fiberEquiv (P : G →+ G) (idem : ∀ t, P (P t) = P t)
    (D : G →+ H) (z : G) :
    {u : G // D (signCut P u) = D z} ≃ {v : G // D v = 0} where
  toFun u := ⟨signCut P u.val - z, by rw [map_sub, u.property, sub_self]⟩
  invFun v := ⟨signCut P (v.val + z), by rw [involution P idem, map_add, v.property, zero_add]⟩
  left_inv u := by
    apply Subtype.ext
    change signCut P (signCut P u.val - z + z) = u.val
    rw [sub_add_cancel, involution P idem]
  right_inv v := by
    apply Subtype.ext
    change signCut P (signCut P (v.val + z)) - z = v.val
    rw [involution P idem, add_sub_cancel_right]

/-- The two swapped profiles always have the required signed difference. -/
theorem complement (P : G →+ G) (D : G →+ H) (v r m : H) (t : G) :
    (v + r + D t - m - D (P t)) - (v + m + D (P t)) - r + (m + m)
      = D (signCut P t) := by
  rw [signCut, map_sub, map_add]
  abel

end Cut

section Entropy
open Real Set

/-- Logarithmic mean bound from a one-variable derivative. -/
theorem logMean {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    2*(x-y) ≤ (x+y)*(log x-log y) := by
  let f : ℝ → ℝ := fun u => (u+y)*(log u-log y)-2*(u-y)
  have hd : ∀ u ∈ Ioi (0:ℝ), HasDerivAt f (log u-log y + y/u - 1) u := by
    intro u hu
    have hn : u ≠ 0 := ne_of_gt hu
    have h := (((hasDerivAt_id' u).add_const y).mul
      ((Real.hasDerivAt_log hn).sub_const (log y))).sub
      (((hasDerivAt_id' u).sub_const y).const_mul (2:ℝ))
    convert h using 1
    field_simp
    ring
  have mono : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi (0:ℝ))
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have pos : 0 < u := interior_subset hu
      rw [(hd u pos).deriv]
      have h := Real.log_le_sub_one_of_pos (div_pos hy pos)
      rw [Real.log_div hy.ne' pos.ne'] at h
      linarith
  have h := mono hy (lt_of_lt_of_le hy hxy) hxy
  simp only [f, sub_self, mul_zero] at h
  linarith

theorem entropyOrdered {a b : ℝ} (hb : 0 < b) (ord : b ≤ a) :
    4*(√a-√b)^2 ≤ (a-b)*(log a-log b) := by
  have ha := lt_of_lt_of_le hb ord
  have h := logMean (Real.sqrt_pos.2 hb) (Real.sqrt_le_sqrt ord)
  rw [Real.log_sqrt ha.le, Real.log_sqrt hb.le] at h
  have p := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Real.sqrt_le_sqrt ord))
  calc
    _ ≤ (√a^2-√b^2)*(log a-log b) := by nlinarith only [p]
    _ = _ := by rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

/-- Sharp scalar inequality for each transition of a thermal jump pair. -/
theorem entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4*(√a-√b)^2 ≤ (a-b)*(log a-log b) := by
  rcases le_total b a with h | h
  · exact entropyOrdered hb h
  · nlinarith only [entropyOrdered ha h]
end Entropy

#print axioms homotopy
#print axioms characterKernel
#print axioms twoOrientations
#print axioms cheap
#print axioms coisotropic
#print axioms swapInjective
#print axioms fiberEquiv
#print axioms complement
#print axioms entropy
end Screening
