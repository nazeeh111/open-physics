import MQSP.Laurent
import Mathlib.Tactic.Abel

/-! Operations on a Laurent row and a block of commuting signed signals. -/
noncomputable section
namespace MQSP
open ComplexConjugate
open scoped Classical

abbrev Row (m : ℕ) := Laurent m × Laurent m
variable {m : ℕ}

def legal (n : ℕ) (r : Row m) : Prop := Word n r.1 r.2
def mon (v : Lattice m) : Laurent m := AddMonoidAlgebra.single v 1
def turn (z : ℂ) (r : Row m) : Row m := (scalar z*r.1, scalar (conj z)*r.2)

def mix (a b : Laurent m) : Row m :=
  (scalar (1/2) * (a+b), scalar (1/2) * (a-b))

/-- Right multiplication by A(a^v). -/
def push (v : Lattice m) (r : Row m) : Row m :=
  mix ((r.1+r.2)*mon v) ((r.1-r.2)*mon (-v))

theorem scalar_mul (a b : ℂ) : (scalar a * scalar b : Laurent m) = scalar (a*b) := by
  rw [scalar, scalar, AddMonoidAlgebra.single_mul_single, add_zero]
  rfl

theorem scalar_add (a b : ℂ) : (scalar a + scalar b : Laurent m) = scalar (a+b) :=
  (Finsupp.single_add _ _ _).symm

theorem scalar_neg (a : ℂ) : (scalar (-a) : Laurent m) = -scalar a :=
  Finsupp.single_neg _ _

theorem scalar_one : (scalar 1 : Laurent m) = 1 := rfl

theorem half : (scalar (1/2) + scalar (1/2) : Laurent m) = 1 := by
  rw [scalar_add, add_halves, scalar_one]

theorem mon_mul (v w : Lattice m) : mon v * mon w = mon (v+w) := by
  rw [mon, mon, AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

theorem mon_zero : mon (0 : Lattice m) = 1 := rfl

theorem turn_one (r : Row m) : turn 1 r = r := by
  simp [turn, scalar_one]

theorem turn_turn (z u : ℂ) (r : Row m) : turn z (turn u r) = turn (u*z) r := by
  simp only [turn, map_mul, ← mul_assoc, scalar_mul, mul_comm z, mul_comm (conj z)]

theorem turn_cancel {z : ℂ} (hz : unitPhase z) (r : Row m) :
    turn (conj z) (turn z r) = r := by
  rw [turn_turn, show z * conj z = 1 from hz, turn_one]

theorem push_sum (v : Lattice m) (r : Row m) :
    (push v r).1 + (push v r).2 = (r.1+r.2)*mon v := by
  let a := (r.1+r.2)*mon v
  let b := (r.1-r.2)*mon (-v)
  change scalar (1/2)*(a+b) + scalar (1/2)*(a-b) = a
  calc
    _ = (scalar (1/2)+scalar (1/2))*a := by ring
    _ = _ := by rw [half, one_mul]

theorem push_diff (v : Lattice m) (r : Row m) :
    (push v r).1 - (push v r).2 = (r.1-r.2)*mon (-v) := by
  let a := (r.1+r.2)*mon v
  let b := (r.1-r.2)*mon (-v)
  change scalar (1/2)*(a+b) - scalar (1/2)*(a-b) = b
  calc
    _ = (scalar (1/2)+scalar (1/2))*b := by ring
    _ = _ := by rw [half, one_mul]

theorem push_push (v w : Lattice m) (r : Row m) :
    push w (push v r) = push (v+w) r := by
  change mix (((push v r).1 + (push v r).2)*mon w)
    (((push v r).1 - (push v r).2)*mon (-w)) = _
  rw [push_sum, push_diff, mul_assoc, mul_assoc, mon_mul, mon_mul, ← neg_add]
  rfl

theorem push_zero (r : Row m) : push 0 r = r := by
  simp only [push, mix, neg_zero, mon_zero, mul_one]
  apply Prod.ext
  · change scalar (1/2) * (r.1+r.2+(r.1-r.2)) = r.1
    calc
      _ = (scalar (1/2)+scalar (1/2))*r.1 := by ring
      _ = _ := by rw [half, one_mul]
  · change scalar (1/2) * (r.1+r.2-(r.1-r.2)) = r.2
    calc
      _ = (scalar (1/2)+scalar (1/2))*r.2 := by ring
      _ = _ := by rw [half, one_mul]

theorem push_real (v : Lattice m) (z : ℂ) (hz : conj z = z) (r : Row m) :
    push v (turn z r) = turn z (push v r) := by
  apply Prod.ext <;> simp only [turn, push, mix, hz] <;> ring

theorem push_imag (v : Lattice m) (z : ℂ) (hz : conj z = -z) (r : Row m) :
    push v (turn z r) = turn z (push (-v) r) := by
  apply Prod.ext <;> simp only [turn, push, mix, hz, scalar_neg, neg_neg] <;> ring

theorem gate_row (j : Fin m) (z : ℂ) (r : Row m) :
    turn z (push (axis j) r) = (lstep j z r.1 r.2, rstep j z r.1 r.2) := by
  apply Prod.ext <;>
    simp only [lstep, rstep, turn, diag, off, pos, neg, push, mix, mon] <;> ring

variable {n : ℕ} {r : Row m}

theorem legal.step (h : legal n r) (j : Fin m) (z : ℂ) (hz : unitPhase z) :
    legal (n+1) (turn z (push (axis j) r)) := by
  rw [gate_row]
  exact Word.append h j z hz

theorem legal.phase (h : legal n r) (z : ℂ) (hz : unitPhase z) :
    legal n (turn z r) := by
  rcases r with ⟨p,q⟩
  change Word n p q at h
  change Word n (scalar z * p) (scalar (conj z) * q)
  cases h with
  | start u hu =>
    rw [mul_zero, scalar_mul]
    exact Word.start _ (hz.mul hu)
  | append h j u hu =>
    convert h.append j (z*u) (hz.mul hu) using 1 <;>
      simp only [lstep, rstep, map_mul, ← mul_assoc, scalar_mul]

theorem i_phase : unitPhase Complex.I := by
  simp [unitPhase, Complex.conj_I, Complex.I_mul_I]

theorem legal.forward (h : legal n r) (j : Fin m) :
    legal (n+1) (push (axis j) r) := by
  simpa only [turn_one] using h.step j 1 (by simp [unitPhase])

theorem legal.backward (h : legal n r) (j : Fin m) :
    legal (n+1) (push (-axis j) r) := by
  have h' := ((h.phase _ i_phase).forward j).phase _ i_phase.bar
  rwa [push_imag _ _ Complex.conj_I, turn_cancel i_phase] at h'

theorem legal.pad (h : legal n r) (j : Fin m) : legal (n+2) r := by
  have hh := (h.forward j).backward j
  rwa [push_push, add_neg_cancel, push_zero] at hh

theorem legal.pad_more (h : legal n r) (j : Fin m) (k : ℕ) : legal (n + 2*k) r := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.pad j

/-- A path to a monomial can include both orientations of a signal. -/
inductive Path : ℕ → Lattice m → Prop
  | nil : Path 0 0
  | fwd {k : ℕ} {v : Lattice m} (a : Path k v) (j : Fin m) :
      Path (k+1) (v + axis j)
  | bwd {k : ℕ} {v : Lattice m} (a : Path k v) (j : Fin m) :
      Path (k+1) (v + -axis j)

theorem axis_sum (j : Fin m) : ∑ i, axis j i = 1 := by simp [axis]

variable {k : ℕ} {v : Lattice m}

theorem Path.parity (h : Path k v) : (∑ i, v i) % 2 = (k : ℤ) % 2 := by
  induction h with
  | nil => simp
  | fwd _ j ih =>
    simp only [Pi.add_apply, Finset.sum_add_distrib, axis_sum, Nat.cast_add, Nat.cast_one]
    omega
  | bwd _ j ih =>
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      axis_sum, Nat.cast_add, Nat.cast_one]
    omega

theorem Path.use (a : Path k v) (h : legal n r) : legal (n+k) (push v r) := by
  induction a with
  | nil => rwa [push_zero, Nat.add_zero]
  | fwd _ j ih =>
    rw [← push_push, ← Nat.add_assoc]
    exact ih.forward j
  | bwd _ j ih =>
    rw [← push_push, ← Nat.add_assoc]
    exact ih.backward j

end MQSP
