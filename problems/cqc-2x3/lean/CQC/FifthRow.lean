import CQC.FifthMatrix
import CQC.FifthControls
import CQC.FifthPivots

/-! Six homogeneous coefficients for one edge of a rectangle.
The odd entry with indices (0,2) is kept separate. The factor
237 is the common denominator of 100/79 and 1/3. -/
namespace CQC.Cover.Boxes.Recorded.Fifth
open CQC.Cover.MomentBlock CQC.Cover.MomentBlock.Corner

def plus (r : Entry) : Pair :=
  ⟨100000000+(r.region.low:ℤ),100000000+(r.region.high:ℤ)⟩

def minus (r : Entry) : Pair :=
  ⟨100000000-(r.region.low:ℤ),100000000-(r.region.high:ℤ)⟩

def inputs (r : Entry) (n i : ℕ) : Pair :=
  ⟨signedWord r.params (4*i+n),signedWord r.params (4*i+(n+1))⟩

def sums (r : Entry) (n : ℕ) (b : Bool) : Pair :=
  ⟨subtotal r n b,subtotal r (n+1) b⟩

def values (r : Entry) (n : ℕ) (k : Fin 6) (i : ℕ) : ℤ :=
  2370000000000000 * product (inputs r n i) (plus r) (minus r) k

def special (r : Entry) (n : ℕ) (k : Fin 6) : ℤ :=
  300 * (product (sums r n true) (minus r) unitPair k +
         product (sums r n false) (plus r) unitPair k) -
  790000000000000 * product (inputs r n 10) (plus r) (minus r) k

def controls (r : Entry) (n : ℕ) (k : Fin 6) :=
  both (matrix (values r n k) (special r n k) 0)

def rowOK (r : Entry) (n : ℕ) :=
  decide (located r n ∧ located r (n+1)) &&
    decide (∀ k : Fin 6, controls r n k = true)

def twoRows (r : Entry) := rowOK r 0 && rowOK r 2

noncomputable section

theorem plus_value (r : Entry) (v : ℝ) :
    (plus r).value v = pos (r.z v) := by
  simp only [Pair.value,plus,Entry.z,axis,Geometry.coord,pos,join,
    Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem minus_value (r : Entry) (v : ℝ) :
    (minus r).value v = neg (r.z v) := by
  simp only [Pair.value,minus,Entry.z,axis,Geometry.coord,neg,join,
    Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem controls_raw {r : Entry} {n : ℕ} {v : ℝ}
    (hc : ∀ k, controls r n k = true) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Raw (matrix (fun i => eval v (fun k => values r n k i)) (eval v (special r n)) 0) := by
  have h (k : Fin 6) := integer_matrix (p := values r n k) (w := special r n k) (hc k)
  have hm := Raw.aggregate h (weight_nonneg hv) (one_pos hv)
  rw [sum_matrix] at hm
  exact hm

end
end CQC.Cover.Boxes.Recorded.Fifth
