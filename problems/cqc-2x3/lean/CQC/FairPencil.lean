import CQC.CoverProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exact leading determinants for the qutrit family. A pair (a,b) represents
a + b i sqrt(3). Multiplying the matrices by 6000 clears all denominators.
The recursive calculation is related to the ordinary complex determinant
by a Laplace expansion, including the determinant of order zero. -/
namespace CQC.Cover.FairBound.Pencil
open Matrix
set_option maxRecDepth 65536
set_option maxHeartbeats 180000000

abbrev Coeff := ℤ × ℤ

def times (a b : Coeff) : Coeff :=
  (a.1 * b.1 - 3 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

noncomputable def radical : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

theorem radical_square : radical^2 = -3 := by
  rw [radical,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

noncomputable def value : Coeff →+ ℂ where
  toFun a := (a.1 : ℂ) + a.2 * radical
  map_zero' := by simp
  map_add' := by
    intro a b
    change (((a.1+b.1:ℤ):ℂ)+((a.2+b.2:ℤ):ℂ)*radical) =
      ((a.1:ℂ)+a.2*radical)+((b.1:ℂ)+b.2*radical)
    push_cast
    ring

theorem value_times (a b : Coeff) : value (times a b) = value a * value b := by
  change ((a.1 * b.1 - 3*a.2*b.2 : ℤ) : ℂ) +
      ((a.1*b.2+a.2*b.1 : ℤ) : ℂ) * radical =
      ((a.1 : ℂ) + a.2 * radical) * ((b.1 : ℂ) + b.2 * radical)
  push_cast
  linear_combination -(a.2 : ℂ) * (b.2 : ℂ) * radical_square

theorem value_sign (i : ℕ) : value ((-1)^i,0) = (-1 : ℂ)^i := by
  change (((-1 : ℤ)^i : ℤ) : ℂ) + ((0:ℤ):ℂ)*radical = _
  simp

def laplace : (n : ℕ) → (Fin n → Fin n → Coeff) → Coeff
  | 0, _ => (1,0)
  | n+1, A => ∑ i : Fin (n+1),
      times (times ((-1)^i.val,0) (A 0 i))
        (laplace n (fun j k => A j.succ (i.succAbove k)))

theorem laplace_det (n : ℕ) (A : Fin n → Fin n → Coeff) :
    value (laplace n A) = det (Matrix.of fun i j => value (A i j)) := by
  induction n with
  | zero =>
    rw [det_fin_zero,laplace]
    change ((1:ℤ) : ℂ) + ((0:ℤ):ℂ)*radical = _
    simp
  | succ n ih =>
    rw [laplace,map_sum,det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [value_times,value_times,value_sign,ih]
    rfl

def diagU (i : ℕ) : ℤ := if i = 0 then 1 else if i = 1 then -1 else 0

/-- s is 6000 times the parameter and e is the additive diagonal shift
in the same grid. The basis order is 00,01,02,10,11,12. -/
def cell (s e : ℤ) (i j : ℕ) : Coeff :=
  let a := i / 3
  let b := i % 3
  let c := j / 3
  let d := j % 3
  let z : ℤ := if a = 0 then 1 else -1
  if a = c then
    if b = d then (6000+e+3000*z,0)
    else (375*z,if (b+3-d)%3 = 1 then -125*z else 125*z)
  else if b = d then (1500*diagU b,0)
  else if b+d = 1 then (0,-s*z)
  else (0,0)

def block (s e : ℤ) (n : ℕ) (i j : Fin n) := cell s e i.val j.val
def exact (s e : ℤ) (n : ℕ) := laplace n (block s e n)
noncomputable def testMatrix (s e : ℤ) (n : ℕ) :=
  Matrix.of fun i j => value (block s e n i j)

theorem exact_det (s e : ℤ) (n : ℕ) :
    value (exact s e n) = det (testMatrix s e n) :=
  laplace_det n (block s e n)

/-- An integer pair in an exact rational interval for det/6000^n,
with imaginary coordinate checked separately. -/
def inBin (s e : ℤ) (n : ℕ) (z : ℤ) : Bool :=
  let d := exact s e n
  decide (d.2 = 0 ∧ z * 6000^n ≤ 100000*d.1 ∧ 100000*d.1 < (z+1)*6000^n)

theorem read_interval {s e : ℤ} {n : ℕ} {z : ℤ} (h : inBin s e n z = true) :
    ∃ r : ℤ, det (testMatrix s e n) = (r:ℂ) ∧
      z * 6000^n ≤ 100000*r ∧ 100000*r < (z+1)*6000^n := by
  have h1 : (exact s e n).2 = 0 ∧ z * 6000^n ≤ 100000*(exact s e n).1 ∧
      100000*(exact s e n).1 < (z+1)*6000^n := of_decide_eq_true h
  refine ⟨(exact s e n).1,?_,h1.2⟩
  rw [← exact_det]
  change ((exact s e n).1 : ℂ) + (exact s e n).2 * radical = _
  rw [h1.1,Int.cast_zero,zero_mul,add_zero]

theorem table :
    inBin 2000 (-6) 1 149900 = true ∧ inBin 2000 (-6) 2 224179 = true ∧
    inBin 2000 (-6) 3 334483 = true ∧ inBin 2000 (-6) 4 79861 = true ∧
    inBin 2000 (-6) 5 10479 = true ∧ inBin 2000 (-6) 6 3847 = true ∧
    inBin 2220 (-6) 1 149900 = true ∧ inBin 2220 (-6) 2 224179 = true ∧
    inBin 2220 (-6) 3 334483 = true ∧ inBin 2220 (-6) 4 62703 = true ∧
    inBin 2220 (-6) 5 1103 = true ∧ inBin 2220 6 6 (-550) = true ∧
    inBin (-2000) 6 6 (-1110) = true := by
  decide +kernel

end CQC.Cover.FairBound.Pencil
#print axioms CQC.Cover.FairBound.Pencil.radical_square
#print axioms CQC.Cover.FairBound.Pencil.value_times
#print axioms CQC.Cover.FairBound.Pencil.laplace_det
#print axioms CQC.Cover.FairBound.Pencil.exact_det
#print axioms CQC.Cover.FairBound.Pencil.read_interval
#print axioms CQC.Cover.FairBound.Pencil.table
