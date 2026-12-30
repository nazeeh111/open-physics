import CQC.PlaneLaw
import CQC.PlaneHessian
import CQC.HiddenClosed
import CQC.OrbitFrame

/-! Represent qubit and outcome entropies along a line that can
end at pure states. Derivatives will be used only in its interior. -/
noncomputable section
namespace CQC.Orbit
open Finset CQC.MomentLift CQC.Hidden
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι] {w c s : ι → ℝ} {d r x z : ℝ}

def qubit (z x : ℝ) := energy (x^2+z^2)/2
def slope (z x : ℝ) := if z = 0 then A x else x*f (x^2+z^2)
def mass (c s : ι → ℝ) (z x : ℝ) (i : ι) := 1+x*c i+z*s i
def classical (w c s : ι → ℝ) (z x : ℝ) :=
  avg w (fun i => mass c s z x i * Real.log (mass c s z x i))
def speed (w c s : ι → ℝ) (z x : ℝ) :=
  avg w (fun i => c i * (Real.log (mass c s z x i)+1))

theorem View.mass_pos (m : View w c s d) (h : x^2+z^2 < 1) (i : ι) :
    0 < mass c s z x i := by
  have b := mul_le_mul_of_nonneg_left (m.norm i) (add_nonneg (sq_nonneg x) (sq_nonneg z))
  unfold mass
  nlinarith only [b,h,sq_nonneg (x*s i-z*c i),sq_nonneg (1+x*c i+z*s i)]

theorem qubit_cont (z : ℝ) : Continuous (qubit z) := by
  have ht := energy_all
  unfold qubit
  fun_prop

theorem classical_cont (w c s : ι → ℝ) (z : ℝ) : Continuous (classical w c s z) := by
  unfold classical avg
  refine continuous_finset_sum _ fun i _ => continuous_const.mul ?_
  exact Real.continuous_mul_log.comp (f := fun x : ℝ => mass c s z x i)
    (by unfold mass;fun_prop)

theorem qubit_deriv (h : x^2+z^2 < 1) : HasDerivAt (qubit z) (slope z x) x := by
  by_cases hz : z = 0
  · subst z
    have v : qubit 0 = g := by
      funext a
      rw [qubit,zero_pow (by decide : 2 ≠ 0),add_zero,Cover.Physical.Bloch.scalar]
      ring
    rw [v,slope,if_pos rfl]
    exact deriv_g (by simpa using h)
  have v : 0 < x^2+z^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
  have a := (deriv_energy v h).comp x (((hasDerivAt_id' x).pow 2).add_const (z^2))
  rw [slope,if_neg hz]
  apply (a.div_const 2).congr_deriv
  ring

omit [Fintype ι] in
theorem mass_deriv (c s : ι → ℝ) (z x : ℝ) (i : ι) :
    HasDerivAt (fun u => mass c s z u i) (c i) x := by
  apply ((((hasDerivAt_id' x).mul_const (c i)).const_add 1).add_const (z*s i)).congr_deriv
  ring

theorem View.classical_deriv (m : View w c s d) (h : x^2+z^2 < 1) :
    HasDerivAt (classical w c s z) (speed w c s z x) x := by
  unfold classical speed avg
  refine HasDerivAt.sum fun i _ => ?_
  have a := mass_deriv c s z x i
  have hu := (m.mass_pos h i).ne'
  apply ((a.mul (a.log hu)).const_mul (w i)).congr_deriv
  congr 1
  field_simp
  ring

end CQC.Orbit
#print axioms CQC.Orbit.View.mass_pos
#print axioms CQC.Orbit.qubit_cont
#print axioms CQC.Orbit.classical_cont
#print axioms CQC.Orbit.qubit_deriv
#print axioms CQC.Orbit.mass_deriv
#print axioms CQC.Orbit.View.classical_deriv
