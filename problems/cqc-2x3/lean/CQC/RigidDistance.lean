import CQC.RigidCycle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Triangular discrimination as a squared distance, with zero
input handled directly. Integrating the six-cycle inequality gives
the coefficient for three labels. -/
noncomputable section
namespace CQC.Cover.Rigidity
open Set Real MeasureTheory
set_option maxHeartbeats 1700000

def tri (x y : ℝ) := (x-y)^2/(x+y)
def wave (x t : ℝ) := x * exp ((-x)*t)
def arc (x y t : ℝ) := (wave x t - wave y t)^2

theorem wave_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun t => wave x t * wave y t) (Ioi 0) ∧
    (∫ t in Ioi 0, wave x t * wave y t) = x*y/(x+y) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, wave]
  have hp : -(x+y) < 0 := by linarith
  have e : (fun t => wave x t * wave y t) =
      fun t => x*y*exp ((-(x+y))*t) := by
    funext t
    unfold wave
    rw [show -(x+y)*t=(-x)*t+(-y)*t by ring, exp_add]
    ring
  rw [e]
  refine ⟨Integrable.const_mul (integrableOn_exp_mul_Ioi hp 0) _,?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi hp]
  rw [mul_zero,Real.exp_zero,neg_div_neg_eq,← mul_div_assoc,mul_one]

theorem arc_identity {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (arc x y) (Ioi 0) ∧
    (∫ t in Ioi 0, arc x y t) = tri x y / 2 := by
  have h1 := wave_product hx hx
  have h2 := wave_product hy hy
  have h3 := wave_product hx hy
  have e : arc x y = fun t =>
      wave x t * wave x t + wave y t * wave y t - 2*(wave x t * wave y t) := by
    funext t
    unfold arc
    ring
  have v (x : ℝ) : x*x/(x+x)=x/2 := by
    by_cases h : x = 0
    · simp [h]
    rw [← two_mul]
    field_simp
    ring
  have ih := Integrable.add'' h1.1 h2.1
  have ik := Integrable.const_mul h3.1 (2:ℝ)
  rw [e]
  refine ⟨ih.sub ik, ?_⟩
  dsimp only
  rw [integral_sub ih ik, integral_add h1.1 h2.1, integral_const_mul, h1.2, h2.2, h3.2,
    v x,v y,tri]
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have ha : x = 0 := by linarith
    have hb : y = 0 := by linarith
    simp [ha,hb]
  field_simp
  ring

def across (x y : Fin 3 → ℝ) :=
  tri (x 0) (y 1)+tri (x 0) (y 2)+tri (x 1) (y 0)+tri (x 1) (y 2)+
  tri (x 2) (y 0)+tri (x 2) (y 1)

def matching (x y : Fin 3 → ℝ) :=
  tri (x 0) (y 0)+tri (x 1) (y 1)+tri (x 2) (y 2)

theorem tri_cycle {x y : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    matching x y ≤ 2 * across x y := by
  let L := fun t => arc (x 0) (y 0) t + arc (x 1) (y 1) t + arc (x 2) (y 2) t
  let R := fun t => arc (x 0) (y 1) t + arc (x 0) (y 2) t + arc (x 1) (y 0) t +
    arc (x 1) (y 2) t + arc (x 2) (y 0) t + arc (x 2) (y 1) t
  have h (i j : Fin 3) : Integrable (arc (x i) (y j)) (volume.restrict (Ioi 0)) :=
    (arc_identity (hx i) (hy j)).1
  have il : Integrable L (volume.restrict (Ioi 0)) := ((h 0 0).add'' (h 1 1)).add'' (h 2 2)
  have ir : Integrable R (volume.restrict (Ioi 0)) :=
    (((((h 0 1).add'' (h 0 2)).add'' (h 1 0)).add'' (h 1 2)).add'' (h 2 0)).add'' (h 2 1)
  have order : ∀ t, L t ≤ 2*R t := fun t =>
    cycle (fun i => wave (x i) t) (fun i => wave (y i) t)
  have hi := integral_mono il (ir.const_mul 2) order
  have val (i j : Fin 3) : (∫ t in Ioi 0, arc (x i) (y j) t) = tri (x i) (y j)/2 :=
    (arc_identity (hx i) (hy j)).2
  rw [integral_const_mul] at hi
  unfold L R at hi
  rw [integral_add ((h 0 0).add'' (h 1 1)) (h 2 2), integral_add (h 0 0) (h 1 1),
    integral_add (((((h 0 1).add'' (h 0 2)).add'' (h 1 0)).add'' (h 1 2)).add'' (h 2 0)) (h 2 1),
    integral_add ((((h 0 1).add'' (h 0 2)).add'' (h 1 0)).add'' (h 1 2)) (h 2 0),
    integral_add (((h 0 1).add'' (h 0 2)).add'' (h 1 0)) (h 1 2),
    integral_add ((h 0 1).add'' (h 0 2)) (h 1 0), integral_add (h 0 1) (h 0 2)] at hi
  simp only [val] at hi
  unfold matching across
  linarith only [hi]

end CQC.Cover.Rigidity
#print axioms CQC.Cover.Rigidity.wave_product
#print axioms CQC.Cover.Rigidity.arc_identity
#print axioms CQC.Cover.Rigidity.tri_cycle
