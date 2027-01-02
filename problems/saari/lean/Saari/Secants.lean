import Saari.MechanicsRigid
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen

/-!
# A one-point rank test for inverse-cube constraints

A linear measurement of all inverse cubes is constant. The squared-length
increments lie in a fixed subspace. If the weighted linear measurement is
injective on this subspace at one point, the whole record is constant.
-/

noncomputable section
open Filter
open scoped Topology
namespace Saari.Secants

variable {J F : Type*} [Fintype J] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Positive divided difference of the decreasing function s ↦ s^(-3/2),
in length variables. Set to zero on a permanently zero diagonal entry. -/
def coeff (x y : ℝ) : ℝ :=
  (x^2 + x*y + y^2) / (x^3 * y^3 * (x+y))

theorem coeff_diag {x : ℝ} (hx : 0 < x) : coeff x x = 3 / (2*x^5) := by
  unfold coeff
  field_simp
  ring

theorem coeff_identity {x y : ℝ} (h : (x = 0 ∧ y = 0) ∨ (0 < x ∧ 0 < y)) :
    coeff x y * (y^2 - x^2) = 1/x^3 - 1/y^3 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hx,hy⟩
  · simp
  unfold coeff
  have hxy := add_pos hx hy
  field_simp
  ring

/-- Restrict a weighted measurement to the admissible increments. -/
def weight (D : Submodule ℝ (J → ℝ)) (M : (J → ℝ) →ₗ[ℝ] F) :
    (J → ℝ) →ₗ[ℝ] (D →L[ℝ] F) where
  toFun a := LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun x : D => M (a * x.val)
      map_add' := by
        intro x y
        simp only [Submodule.coe_add, mul_add, map_add]
      map_smul' := by
        intro c x
        simp only [SetLike.mk_smul_mk, Submodule.coe_smul_of_tower,
          mul_smul_comm, map_smul, RingHom.id_apply] }
  map_add' := by
    intro a b
    refine ContinuousLinearMap.ext fun x => ?_
    change M ((a+b)*x.val) = M (a*x.val) + M (b*x.val)
    rw [add_mul, map_add]
  map_smul' := by
    intro c a
    refine ContinuousLinearMap.ext fun x => ?_
    change M ((c • a)*x.val) = c • M (a*x.val)
    rw [smul_mul_assoc, map_smul]

def squares (r : J → ℝ) : J → ℝ := fun e => (r e)^2

def invCube (r : J → ℝ) : J → ℝ := fun e => 1/(r e)^3

def diagonal (r : J → ℝ) : J → ℝ := fun e => coeff (r e) (r e)

theorem zero_step (D : Submodule ℝ (J → ℝ)) (M : (J → ℝ) →ₗ[ℝ] F)
    (x y : J → ℝ) (hxy : ∀ e, (x e = 0 ∧ y e = 0) ∨ (0 < x e ∧ 0 < y e))
    (hD : squares y - squares x ∈ D) (hM : M (invCube x) = M (invCube y))
    (hI : Function.Injective (weight D M (fun e => coeff (x e) (y e)))) :
    y = x := by
  let d : D := ⟨squares y - squares x, hD⟩
  have hd : d = 0 := by
    apply hI
    rw [map_zero]
    change M ((fun e => coeff (x e) (y e)) * (squares y - squares x)) = 0
    have he : (fun e => coeff (x e) (y e)) * (squares y - squares x) =
        invCube x - invCube y := by
      exact funext fun e => coeff_identity (hxy e)
    rw [he, map_sub, hM, sub_self]
  have hs : squares y = squares x := sub_eq_zero.mp (congrArg Subtype.val hd)
  funext e
  have h : (y e)^2 = (x e)^2 := congrFun hs e
  rcases hxy e with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact hy.trans hx.symm
  nlinarith

/-- One injective weighted matrix anywhere on a connected parameter
space suffices. The parameter need not be physical time. -/
theorem constant {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (D : Submodule ℝ (J → ℝ)) (M : (J → ℝ) →ₗ[ℝ] F)
    (r : A → J → ℝ) (x : A) (hc : Continuous r)
    (hp : ∀ e, (∀ t, r t e = 0) ∨ (∀ t, 0 < r t e))
    (hD : ∀ t, squares (r t) - squares (r x) ∈ D)
    (hM : ∀ t, M (invCube (r x)) = M (invCube (r t)))
    (hI : Function.Injective (weight D M (diagonal (r x)))) :
    ∀ t, r t = r x := by
  let a (t : A) (e : J) := coeff (r x e) (r t e)
  have ha : Continuous a := by
    refine continuous_pi fun e => ?_
    have he := (continuous_apply e).comp hc
    rcases hp e with hz | hz
    · simpa [Function.comp_def, a, hz] using
        (continuous_const : Continuous (fun _ : A => coeff 0 0))
    have hx := hz x
    change Continuous (fun t => coeff (r x e) (r t e))
    unfold coeff
    refine Continuous.div ?_ ?_ (fun t => ?_)
    · fun_prop
    · fun_prop
    · have ht := hz t
      positivity
  have hw : Continuous (fun t => weight D M (a t)) := by
    apply continuous_clm_apply.mpr
    intro y
    change Continuous (fun t => M (a t * y.val))
    exact M.continuous_of_finiteDimensional.comp (ha.mul continuous_const)
  have ho : IsOpen {t | r t = r x} := by
    rw [isOpen_iff_eventually]
    intro t ht
    change r t = r x at ht
    have hit : Function.Injective (weight D M (a t)) := by
      have he : a t = diagonal (r x) := by
        funext e
        simp only [a, diagonal, ht]
      rw [he]
      exact hI
    have h := (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ)
      (E := D) (F := F)).preimage hw
    filter_upwards [h.eventually_mem (x := t) hit] with z hz
    refine zero_step D M _ _ ?_ (hD z) (hM z) hz
    intro e
    rcases hp e with he | he
    · exact Or.inl ⟨he x,he z⟩
    · exact Or.inr ⟨he x,he z⟩
  have hall := (show IsClopen {t | r t = r x} from
    ⟨isClosed_eq hc continuous_const, ho⟩).eq_univ ⟨x,rfl⟩
  intro t
  have hm : t ∈ {t | r t = r x} := by rw [hall]; exact Set.mem_univ t
  exact hm

end Saari.Secants
