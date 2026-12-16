import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Mark one of seven qubits. The three rows below are the output-weight
0, 1 and 2 rows of the binary Pauli transform (alphabet size four).
The finite calculation is over integers. The weights can be arbitrary reals. -/

namespace Q733.Split
noncomputable section

abbrev Bin := Fin 2 × Fin 7
def K6 (a b : ℕ) : ℤ :=
  let j : ℤ := b
  if a = 0 then 1 else if a = 1 then 18 - 4*j else
  (9*(6-j)*(5-j) - 6*j*(6-j) + j*(j-1)) / 2

def K1 (a b : ℕ) : ℤ := if a = 0 then 1 else 3 - 4*(b:ℤ)
def base (i j : Bin) : ℤ := if i = j then 1 else 0

def bRow (i j : Bin) : ℤ :=
  3 * K1 i.1.val j.1.val * K6 i.2.val j.2.val

def dRow (i j : Bin) : ℤ := bRow i j - 128 * base i j
def sRow (i j : Bin) : ℤ := (-1:ℤ)^(j.1.val + j.2.val) * bRow i j
def slack (j : Bin) : ℤ :=
  12*base (0,0) j - 14*(base (1,0) j + base (1,1) j) -
  (10*base (0,1) j + 4*base (0,2) j + 9*base (0,3) j +
    14*base (1,0) j + 12*base (1,2) j + 3*base (1,3) j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rows : ∀ j : Bin, 128 * slack j =
    8*sRow (0,1) j + 16*sRow (1,0) j -
    (48*dRow (0,0) j + 20*dRow (0,1) j + 8*dRow (0,2) j +
      8*dRow (1,0) j + 4*dRow (1,1) j) := by
  decide +kernel

def mass (A : Bin → ℝ) (r : Bin → ℤ) := ∑ j, (r j : ℝ) * A j

lemma atom (A : Bin → ℝ) (i : Bin) : mass A (base i) = A i := by
  simp [mass, base]

theorem slack_identity (A : Bin → ℝ) :
    128 * (12*A (0,0) - 14*(A (1,0)+ A (1,1)) -
      (10*A (0,1)+4*A (0,2)+9*A (0,3)+14*A (1,0)+12*A (1,2)+3*A (1,3))) =
    8*mass A (sRow (0,1)) + 16*mass A (sRow (1,0)) -
    (48*mass A (dRow (0,0)) + 20*mass A (dRow (0,1)) + 8*mass A (dRow (0,2)) +
       8*mass A (dRow (1,0)) + 4*mass A (dRow (1,1))) := by
  have eq (j : Bin) := congrArg (fun z : ℤ => (z : ℝ) * A j) (rows j)
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => eq j)
  simp only [slack] at h
  push_cast at h
  simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at h
  simp only [mass, base] at h ⊢
  simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] using h

/-- The split inequality follows solely from the displayed transform rows,
the low-weight Knill--Laflamme equalities, and nonnegative masses. -/
theorem incident (A : Bin → ℝ) (h0 : A (0,0) = 1) (ha : ∀ i, 0 ≤ A i)
    (d00 : mass A (dRow (0,0)) = 0)
    (d01 : mass A (dRow (0,1)) = 0)
    (d02 : mass A (dRow (0,2)) = 0)
    (d10 : mass A (dRow (1,0)) = 0)
    (d11 : mass A (dRow (1,1)) = 0)
    (s01 : 0 ≤ mass A (sRow (0,1))) (s10 : 0 ≤ mass A (sRow (1,0))) :
    2*A (1,0) + A (1,1) ≤ 6/7 := by
  linarith only [slack_identity A, h0, ha (0,1), ha (0,2), ha (0,3),
    ha (1,2), ha (1,3), d00, d01, d02, d10, d11, s01, s10]

end
end Q733.Split
