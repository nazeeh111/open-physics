import Lift
import Routes

/-!
An exact, unassisted capacity theorem for the tensor product with
half damping, all the way to the depolarizing cloning threshold.
-/
open DepolarizingCriterion Matrix
open scoped Matrix ComplexOrder ENNReal
noncomputable section
namespace QubitCapacity.Packed
open QubitCapacity.Rail
open QubitCapacity.Joint

section Entries

variable {d : ℕ}

def basis (a : Fin d) (i : Fin d) := if i = a then (1 : ℂ) else 0

def state (e : In → Fin d) (i : Fin d) : ℂ :=
  (Six.s:ℂ)*basis (e (Six.anchor false false)) i + basis (e (Six.anchor false true)) i +
    (basis (e (Six.anchor true false)) i + (Six.s:ℂ)*basis (e (Six.anchor true true)) i)

lemma basis_unit (a : Fin d) : normSq (basis a) = 1 := by
  simp [normSq,basis,apply_ite Complex.normSq]

def combine (f : In → ℂ) :=
  (Six.s:ℂ)*f (Six.anchor false false) + f (Six.anchor false true) +
    (f (Six.anchor true false) + (Six.s:ℂ)*f (Six.anchor true true))

lemma combine_smul (f : In → ℝ) (c : ℂ) :
    combine (fun a => c * (f a : ℂ)) = c * (Six.onAnchor f : ℂ) := by
  simp only [combine, Six.onAnchor, Complex.ofReal_add, Complex.ofReal_mul]
  ring

lemma state_sum (e : In → Fin d) (f : Fin d → ℂ) :
    (∑ x, state e x * f x) = combine (fun a => f (e a)) := by
  simp [state, basis, combine, add_mul, ite_mul, Finset.sum_add_distrib]

lemma state_real (e : In → Fin d) (i : Fin d) : star (state e i) = state e i := by
  simp [state, basis, apply_ite star]

lemma entry {d' : ℕ} (C : QuantumChannel d d') (e : In → Fin d) (v : Fin d → ℂ)
    (i j : Fin d') :
    C.apply (ketBra v (state e)) i j =
      ∑ x, v x * combine (fun b => unitEntry C x (e b) i j) := by
  rw [apply_eq_sum_unitEntry]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ketBra, Matrix.of_apply, state_real, mul_assoc, ← Finset.mul_sum]
  rw [state_sum]

lemma pole_formula {d' : ℕ} (C : QuantumChannel d d') (e : In → Fin d) (i j : Fin d') :
    C.apply (ketBra (state e) (state e)) i j =
      combine (fun a => combine (fun b => unitEntry C (e a) (e b) i j)) := by
  rw [entry, state_sum]

lemma tangent_formula {d' : ℕ} (C : QuantumChannel d d') (e : In → Fin d) (i j : Fin d') :
    C.apply (ketBra (basis (e Six.direction)) (state e)) i j =
      combine (fun b => unitEntry C (e Six.direction) (e b) i j) := by
  rw [entry]
  simp [basis, ite_mul]
end Entries

def castM (M : Six.M) : Matrix Out Out ℂ := Matrix.of fun i j => M i j

lemma castM_add (M N : Six.M) : castM (M+N) = castM M + castM N := by
  ext i j
  simp [castM]

lemma castM_mul (M N : Six.M) : castM (M*N) = castM M * castM N := by
  ext i j
  simp [castM, Matrix.mul_apply]

lemma castM_adj (M : Six.M) : (castM M)ᴴ = castM Mᵀ := by
  ext i j
  simp [castM]

lemma castM_trace (M : Six.M) : (castM M).trace.re = M.trace := by
  simp [castM, Matrix.trace, Matrix.diag]

theorem physical_pole (q : ℝ) (h0 : 0 ≤ t q) (h1 : t q ≤ 1) (z : Spec) :
    Lift.cut (fun i => lab (z,i))
        (((paired q h0 h1).tensorPow 6).apply (ketBra (state wireIn) (state wireIn))) =
      (weight q z : ℂ) • castM (Six.rho (t q)) := by
  ext i j
  simp only [Lift.cut, Matrix.of_apply, pole_formula, physical, effective,
    combine_smul, Six.pole_on_units, Matrix.smul_apply, smul_eq_mul, castM, Six.rho]

theorem physical_tangent (q : ℝ) (h0 : 0 ≤ t q) (h1 : t q ≤ 1) (z : Spec) :
    Lift.cut (fun i => lab (z,i))
        (((paired q h0 h1).tensorPow 6).apply
          (ketBra (basis (wireIn Six.direction)) (state wireIn))) =
      (weight q z : ℂ) • castM (Six.transition (t q)) := by
  ext i j
  simp only [Lift.cut, Matrix.of_apply, tangent_formula, physical, effective,
    combine_smul, Six.tangent_on_units, Matrix.smul_apply, smul_eq_mul, castM, Six.transition]

theorem violation (q : ℝ) (h0 : 0 ≤ t q) (h1 : t q ≤ 1) (hq : q < 1/4) :
    ¬ SatisfiesQuadCriterion ((paired q h0 h1).tensorPow 6) := by
  refine Lift.criterion _ (state wireIn) (basis (wireIn Six.direction)) (basis_unit _)
    lab lab_injective (fun z => (weight q z : ℂ)) (sum_weights q)
    (castM (Six.rho (t q))) (castM (Six.transition (t q))) (castM (Six.witness (t q)))
    (physical_pole q h0 h1) (physical_tangent q h0 h1) ?_ ?_
  · rw [← castM_mul, ← castM_mul, ← castM_add, Six.sylvester (by unfold t; linarith)]
  · rw [castM_adj, ← castM_mul, castM_trace, ← Matrix.trace_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.trace_mul_comm]
    exact Six.strict_q hq

theorem positive (q : ℝ) (h0 : 0 ≤ q) (hq : q < 1/4) :
    0 < quantumCapacity ((depolChannel (1-4*q/3) (by linarith) (by linarith)).tensor A) :=
  quantumCapacity_pos_of_violation _ (by decide : 0 < 6)
    (violation q (by unfold t; linarith) (by unfold t; linarith) hq)

theorem codes (q : ℝ) (h0 : 0 ≤ q) (hq : q < 1/4) :
    Codes ((depolChannel (1-4*q/3) (by linarith) (by linarith)).tensor A) :=
  (codes_iff_positive _).mpr (positive q h0 hq)

end QubitCapacity.Packed
#print axioms QubitCapacity.Lift.criterion
#print axioms QubitCapacity.Packed.physical
#print axioms QubitCapacity.Packed.effective
#print axioms QubitCapacity.Packed.physical_pole
#print axioms QubitCapacity.Packed.physical_tangent
#print axioms QubitCapacity.Packed.violation
#print axioms QubitCapacity.Packed.positive
#print axioms QubitCapacity.Packed.codes
