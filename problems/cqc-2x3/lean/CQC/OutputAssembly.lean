import CQC.OutputCosts
import CQC.OutputBorder
import CQC.BoundRoute

/-! Assemble the integer tables from the very same signed coefficients,
moments and series as the real-bound construction. -/
namespace CQC.Cover.Boxes.Output
open CQC.Cover.Grid Recorded TestMatrix

variable {V : Zone}

def bForm (L : Frame) (p : ArrayAt) (h : Scalar) (i : ℕ) (z : Scalar) :=
  initial L (bRead p h i) h (p (i+19)) (p (i+20)) (p (i+21)) (p (i+22)) (p (i+23)) z z

def bRow (L : Frame) (p : ArrayAt) (h : Scalar) (i : ℕ) (x z D E : Scalar) :=
  direction L (bRead p h i) h (p (i+19)) (p (i+20)) (p (i+17)) (p (i+18)) x z D E 1

def prepareB (p : ArrayAt) (x z dx ex dz ez : Scalar) (N D : Block) : Plain 2 :=
  let L := standard
  let R := flip L
  let h := p 0
  let k := two-h
  let E := bForm L p h 6 z + bForm R p k 30 x -
    (fraction 1 100000000 : Scalar) • reserve -
    (p 2 • band L x + p 3 • band R z + p 4 • spend L x z + p 5 • spend R z x)
  let F := p 4 • recover L x z + p 5 • recover R z x
  ⟨E-N,E-N+F+D,![bRow L p h 6 x z dz ez,bRow R p k 30 z x dx ex],![h,k]⟩

def prepareT (p : ArrayAt) (x z dx ex W θ : Scalar) (N D : Block) : Plain 1 :=
  let h := weight x z θ (p 2) (p 1)
  let L := standard
  let m := tRead p
  let A := backForm m x (p 19) 0 (p 21) (p 22) (p 23) -
    (h*fraction 107 500) • square (L 0)
  let E := A + expense L z (p 2) (p 1) (p 3) -
    (fraction 1 1000000 : Scalar) • reserve
  let F := refund L z (p 2) (p 1)
  ⟨E-N,E-N+F+D,![backRow m x z (p 20) (p 19) 0 dx ex W],![1]⟩

def prepareU (p : ArrayAt) (x z dx ex dz ez W R θ : Scalar) (N D : Block) :
    Pivoted :=
  let L := standard
  let H := sRead p
  let A := frontForm p D x z +
    backForm H x (p 42) (half (c*p 38)) (p 44) (p 45) (p 46)
  let G := frontRow p D z dz ez W
  let S := backRow H x z (p 43) (p 42) (half (c*p 38)) dx ex R
  let K := (fraction 9 4*p 4) • square (L 0)
  let E := A + expense L z (p 6) 0 (p 7) - K -
    (fraction 1 100000000 : Scalar) • reserve - N
  let F := refund L z (p 6) 0 - (two : Scalar) • cross (L 1) G + K
  let a := D 1 2
  let g := D 1 5
  { A := E
    B := E+F+D
    m := ![x • (G-shifted a (p 2) g), S]
    h := ![p 0-p 3,two-p 0]
    k := upper a (p 2) g
    p := p 3
    numerator := budget x z (p 0) θ (p 6) }

theorem bForm_eq (L : Enclose.Frame V) (p : Enclose.ArrayAt V) (h : Bound V)
    (i : ℕ) (z : Bound V) :
    mat (Enclose.bForm L p h i z) = bForm (mat L) (vec p) (pack h) i (pack z) := by
  rw [Enclose.bForm,initial_eq,bRead_eq]
  rfl

theorem bRow_eq (L : Enclose.Frame V) (p : Enclose.ArrayAt V) (h : Bound V)
    (i : ℕ) (x z D E : Bound V) :
    vec (Enclose.bRow L p h i x z D E) =
      bRow (mat L) (vec p) (pack h) i (pack x) (pack z) (pack D) (pack E) := by
  rw [Enclose.bRow,direction_eq,bRead_eq]
  rfl

set_option maxHeartbeats 1200000

theorem prepareB_eq (p : Enclose.ArrayAt V) (x z dx ex dz ez : Bound V)
    (N D : Enclose.Block V) :
    plain (Enclose.prepareB p x z dx ex dz ez N D) =
      prepareB (vec p) (pack x) (pack z) (pack dx) (pack ex)
        (pack dz) (pack ez) (mat N) (mat D) := by
  simp only [plain,Enclose.prepareB,mat_add,mat_sub,mat_scale,bForm_eq,band_eq,spend_eq,
    recover_eq,reserve_eq,pair_eq,two_eq,bRow_eq,flip_eq,standard_eq]
  rfl

theorem one_row (x : Enclose.Line V) : mat ![x] = ![vec x] := by
  funext i
  fin_cases i
  rfl

theorem one_scalar (x : Bound V) : vec ![x] = ![pack x] := by
  funext i
  fin_cases i
  rfl

theorem prepareT_eq (p : Enclose.ArrayAt V) (x z dx ex W θ : Bound V)
    (N D : Enclose.Block V) :
    plain (Enclose.prepareT p x z dx ex W θ N D) =
      prepareT (vec p) (pack x) (pack z) (pack dx) (pack ex)
        (pack W) (pack θ) (mat N) (mat D) := by
  simp only [plain,Enclose.prepareT,mat_add,mat_sub,mat_scale,backForm_eq,square_eq,
    expense_eq,refund_eq,reserve_eq,one_row,one_scalar,backRow_eq,tRead_eq,standard_row,standard_eq]
  rfl

theorem prepareU_eq (p : Enclose.ArrayAt V) (x z dx ex dz ez W R θ : Bound V)
    (N D : Enclose.Block V) :
    pivoted (Enclose.prepareU p x z dx ex dz ez W R θ N D) =
      prepareU (vec p) (pack x) (pack z) (pack dx) (pack ex) (pack dz) (pack ez)
        (pack W) (pack R) (pack θ) (mat N) (mat D) := by
  simp only [pivoted,plain,Enclose.prepareU,mat_add,mat_sub,mat_scale,frontForm_eq,backForm_eq,
    expense_eq,refund_eq,reserve_eq,square_eq,cross_eq,pair_eq,two_eq,vec_scale,vec_sub,
    shifted_eq,frontRow_eq,backRow_eq,upper_eq,sRead_eq,standard_row,standard_eq]
  rfl

end CQC.Cover.Boxes.Output
