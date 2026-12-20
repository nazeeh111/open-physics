import MQSP.Search
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Match the finite search to the full Laurent matrix identity, with both
diagonal phase factors and the minus sign on the lower left. -/
noncomputable section
namespace MQSP
open ComplexConjugate
open scoped Classical

variable {m : ℕ}

def reversedMon : Multiplicative (Lattice m) →* Laurent m where
  toFun v := mon (-v.toAdd)
  map_one' := by change mon (- (0 : Lattice m)) = 1; rw [neg_zero, mon_zero]
  map_mul' x y := by
    change mon (-(x.toAdd+y.toAdd)) = mon (-x.toAdd) * mon (-y.toAdd)
    rw [mon_mul, neg_add]

def scalars : ℂ →+* Laurent m :=
  AddMonoidAlgebra.singleZeroRingHom.comp (starRingEnd ℂ)

/-- Conjugate each coefficient and negate the multiexponent. -/
def adjoint : Laurent m →+* Laurent m :=
  AddMonoidAlgebra.liftNCRingHom scalars reversedMon (fun _ _ => Commute.all _ _)

theorem adjoint_single (v : Lattice m) (z : ℂ) :
    adjoint (AddMonoidAlgebra.single v z) = AddMonoidAlgebra.single (-v) (conj z) := by
  change AddMonoidAlgebra.liftNC (scalars (m := m)).toAddMonoidHom reversedMon
    (AddMonoidAlgebra.single v z) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change AddMonoidAlgebra.single (0 : Lattice m) (conj z) *
    AddMonoidAlgebra.single (-v) 1 = _
  rw [AddMonoidAlgebra.single_mul_single, mul_one, zero_add]

@[simp] theorem adjoint_scalar (z : ℂ) : adjoint (scalar z : Laurent m) = scalar (conj z) := by
  rw [scalar, adjoint_single, neg_zero]
  rfl

@[simp] theorem adjoint_diag (j : Fin m) : adjoint (diag j) = diag j := by
  simp only [diag, pos, neg, map_mul, map_add, adjoint_scalar, map_div₀, map_one,
    map_ofNat, adjoint_single, neg_neg, add_comm]

@[simp] theorem adjoint_off (j : Fin m) : adjoint (off j) = -off j := by
  simp only [off, pos, neg, map_mul, map_sub, adjoint_scalar, map_div₀, map_one,
    map_ofNat, adjoint_single, neg_neg]
  rw [← mul_neg, neg_sub]

abbrev Mat (m : ℕ) := Matrix (Fin 2) (Fin 2) (Laurent m)

def phaseMat (z : ℂ) : Mat m := !![scalar z, 0; 0, scalar (conj z)]
def signalMat (j : Fin m) : Mat m := !![diag j, off j; off j, diag j]
def frame (P Q : Laurent m) : Mat m := !![P, Q; -adjoint Q, adjoint P]

def Circuit.matrix : Circuit m → Mat m
  | .start z => phaseMat z
  | .append c j z => c.matrix * signalMat j * phaseMat z

theorem frame_mul (P Q : Laurent m) (j : Fin m) (z : ℂ) :
    frame P Q * signalMat j * phaseMat z = frame (lstep j z P Q) (rstep j z P Q) := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, frame, signalMat, phaseMat, lstep, rstep] <;> ring

theorem Circuit.matrix_eq (c : Circuit m) : c.matrix = frame c.row.1 c.row.2 := by
  induction c with
  | start z =>
    simp [Circuit.matrix, Circuit.row, phaseMat, frame]
  | append c j z ih =>
    rw [Circuit.matrix, ih, frame_mul, Circuit.row, gate_row]

theorem Circuit.of_Word {n : ℕ} {P Q : Laurent m} (h : Word n P Q) :
    ∃ c : Circuit m, c.valid ∧ c.steps = n ∧ c.row = (P,Q) := by
  induction h with
  | start z hz => exact ⟨.start z, hz, rfl, rfl⟩
  | append _ j z hz ih =>
    obtain ⟨c, hc, hn, he⟩ := ih
    exact ⟨.append c j z, ⟨hc, hz⟩, congrArg Nat.succ hn, by rw [Circuit.row, he, gate_row]⟩

theorem unitPhase.angle {z : ℂ} (hz : unitPhase z) :
    ∃ t : ℝ, z = Complex.exp (t * Complex.I) := by
  have hn : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj, Complex.ofReal_one]
    exact hz
  have hn' : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  refine ⟨z.arg, ?_⟩
  simpa only [hn', Complex.ofReal_one, one_mul] using (Complex.norm_mul_exp_arg_mul_I z).symm

theorem recovered_matrix (j₀ : Fin m) (n : ℕ) (P : Laurent m) (c : Circuit m)
    (hc : c ∈ recover j₀ n P) :
    c.valid ∧ c.steps = n ∧ c.matrix = frame P c.row.2 := by
  obtain ⟨hv, hn, he, _⟩ := recover_sound j₀ n P c hc
  exact ⟨hv, hn, by rw [Circuit.matrix_eq, he]⟩

/-- No specified-pair hypothesis. The finite search on the left depends
on n and P alone, with an arbitrary padding coordinate. -/
theorem synthesis (j₀ : Fin m) (n : ℕ) (P : Laurent m) :
    (recover j₀ n P).Nonempty ↔
      ∃ c : Circuit m, c.valid ∧ c.steps = n ∧ c.matrix 0 0 = P := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hv, hn, he⟩ := recovered_matrix j₀ n P c hc
    exact ⟨c, hv, hn, by rw [he]; rfl⟩
  · rintro ⟨c,hv,hn,he⟩
    have h : Word c.steps c.row.1 c.row.2 := Circuit.valid_legal hv
    rw [Circuit.matrix_eq] at he
    change c.row.1 = P at he
    rw [he, hn] at h
    exact (recover_iff j₀ n P).mpr ⟨_, h⟩

end MQSP
