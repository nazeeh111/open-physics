import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Two symmetric matrices in the record problem

These algebraic identities include the off-diagonal construction in
both directions and the coordinate exchange in the endpoint term.
-/
open Matrix
namespace Cloning.TwoBlocks
noncomputable section

variable {I J K : Type*}

def dbl (x y : Matrix I J ℝ) : Matrix (I ⊕ I) (J ⊕ J) ℝ := fromBlocks x 0 0 y
def off (x y : Matrix I J ℝ) : Matrix (I ⊕ I) (J ⊕ J) ℝ := fromBlocks 0 x y 0

theorem offTranspose (x y : Matrix I J ℝ) :
    (off x y)ᵀ = off yᵀ xᵀ := by simp [off,fromBlocks_transpose]

theorem dblTranspose (x y : Matrix I J ℝ) :
    (dbl x y)ᵀ = dbl xᵀ yᵀ := by simp [dbl,fromBlocks_transpose]

theorem dblAdd (x y z w : Matrix I J ℝ) :
    dbl x y + dbl z w = dbl (x+z) (y+w) := by simp [dbl,fromBlocks_add]

theorem offAdd (x y z w : Matrix I J ℝ) :
    off x y + off z w = off (x+z) (y+w) := by simp [off,fromBlocks_add]

section
variable [Fintype J] (x y : Matrix I J ℝ) (z w : Matrix J K ℝ)

theorem dd : dbl x y * dbl z w = dbl (x*z) (y*w) := by
  simp [dbl,fromBlocks_multiply]

theorem doMul : dbl x y * off z w = off (x*z) (y*w) := by
  simp [dbl,off,fromBlocks_multiply]

theorem od : off x y * dbl z w = off (x*w) (y*z) := by
  simp [dbl,off,fromBlocks_multiply]

theorem oo : off x y * off z w = dbl (x*w) (y*z) := by
  simp [dbl,off,fromBlocks_multiply]

end

def lift (X : Matrix I J ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks 0 X Xᵀ 0

theorem liftSymm (X : Matrix I J ℝ) : (lift X)ᵀ = lift X := by
  simp [lift,fromBlocks_transpose]

theorem liftOrthogonal [Fintype I] [Fintype J] (X Y : Matrix I J ℝ)
    (h : X * Yᵀ = 0) (k : Xᵀ * Y = 0) : lift X * lift Y = 0 := by
  simp [lift,fromBlocks_multiply,h,k]

section
variable [Fintype I]

theorem dblTrace (x y : Matrix I I ℝ) :
    trace (dbl x y) = trace x + trace y := by
  simp [trace,diag,dbl,Fintype.sum_sum_type,fromBlocks]

theorem liftTrace [Fintype J] (X Y : Matrix I J ℝ) :
    trace (lift X * lift Y) = 2 * trace (Xᵀ * Y) := by
  have h : trace (X * Yᵀ) = trace (Xᵀ * Y) := by
    rw [← trace_transpose (X * Yᵀ),transpose_mul,transpose_transpose,trace_mul_comm]
  have t : trace (lift X * lift Y) = trace (X * Yᵀ) + trace (Xᵀ * Y) := by
    unfold lift
    rw [fromBlocks_multiply]
    simp [trace,Fintype.sum_sum_type,diag,fromBlocks]
  rw [t,h,two_mul]

theorem forward (A B S T : Matrix I I ℝ)
    (hs : Sᵀ * A * S = A) (ht : Tᵀ * B * T = B) :
    (off S T)ᵀ * dbl A B * off S T = dbl B A ∧
    dbl A B * off S T = off (A*S) (B*T) := by
  rw [offTranspose,od,oo,hs,ht,doMul]
  exact ⟨rfl,rfl⟩

theorem forwardOverlap (A B C D E F G H : Matrix I I ℝ) :
    trace (dbl A B * dbl B A) + trace (dbl C D * dbl D C) +
      2 * trace (off E F * off G H) =
      2 * (trace (A*B) + trace (C*D) + trace (E*H) + trace (G*F)) := by
  simp only [dd,oo,dblTrace]
  rw [trace_mul_comm B A,trace_mul_comm D C,trace_mul_comm F G]
  ring

theorem reverseOverlap (X Y V W Z T : Matrix I I ℝ) :
    trace (dbl X Y * dbl Y X) + trace (dbl V W * dbl W V) +
      trace (off Z Zᵀ * off Tᵀ T) + trace (off T Tᵀ * off Zᵀ Z) =
    2 * (trace (X*Y) + trace (V*W) + 2 * trace (Z*T)) := by
  simp only [dd,oo,dblTrace,← transpose_mul,trace_transpose]
  rw [trace_mul_comm Y X,trace_mul_comm W V,trace_mul_comm T Z]
  ring

theorem reverseSquares (X Y Z : Matrix I I ℝ) (a : X*Z = Z*Y)
    (b : Zᵀ * X = Y * Zᵀ) (c : Z*Zᵀ = X*X) (d : Zᵀ*Z = Y*Y) :
    (dbl X Y + off Z Zᵀ) * (dbl X Y - off Z Zᵀ) = 0 := by
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, dd,doMul,od,oo,a,← b,c,d]
  rw [sub_add_sub_cancel,sub_self]

theorem reverseSeparate (X Y V W Z T : Matrix I I ℝ)
    (h₁ : X*V = 0) (h₂ : Y*W = 0) (h₃ : X*T = 0)
    (h₄ : Y*Tᵀ = 0) (h₅ : Z*W = 0) (h₆ : Zᵀ*V = 0)
    (h₇ : Z*Tᵀ = 0) (h₈ : Zᵀ*T = 0) :
    dbl X Y * dbl V W = 0 ∧ dbl X Y * off T Tᵀ = 0 ∧
    off Z Zᵀ * dbl V W = 0 ∧ off Z Zᵀ * off T Tᵀ = 0 := by
  rw [dd,doMul,od,oo,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  simp [off,dbl]

variable [DecidableEq I]
theorem reverseOne (X U : Matrix I I ℝ) (hx : Xᵀ = X) (hu : U*Uᵀ = 1) :
    let Y := Uᵀ*X*U
    let Z := X*U
    (dbl X Y + off Z Zᵀ) * (dbl X Y - off Z Zᵀ) = 0 := by
  have collapse (M N : Matrix I I ℝ) : M*U*(Uᵀ*N)=M*N := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc M U,hu,Matrix.mul_one]
  apply reverseSquares
  · rw [← Matrix.mul_assoc (X*U),collapse,Matrix.mul_assoc X X U]
  · rw [transpose_mul,hx,collapse]
  · rw [transpose_mul,hx,collapse]
  · rw [transpose_mul,hx,← Matrix.mul_assoc (Uᵀ*X*U),collapse,Matrix.mul_assoc (Uᵀ*X) X U]

theorem reverseTwo (X V U : Matrix I I ℝ) (hx : Xᵀ = X) (hv : Vᵀ = V)
    (h : X*V = 0) (hu : U*Uᵀ = 1) :
    let Y := Uᵀ*X*U
    let W := Uᵀ*V*U
    let Z := X*U
    let T := V*U
    dbl X Y * dbl V W = 0 ∧ dbl X Y * off T Tᵀ = 0 ∧
    off Z Zᵀ * dbl V W = 0 ∧ off Z Zᵀ * off T Tᵀ = 0 := by
  have hxv : Uᵀ * X * V = 0 := by rw [Matrix.mul_assoc,h,Matrix.mul_zero]
  have collapse (M : Matrix I I ℝ) : M*U*(Uᵀ*V)=M*V := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc M U,hu,Matrix.mul_one]
  apply reverseSeparate
  · exact h
  · rw [← Matrix.mul_assoc (Uᵀ*X*U),collapse,hxv,Matrix.zero_mul]
  · rw [← Matrix.mul_assoc,h,Matrix.zero_mul]
  · rw [transpose_mul,hv,collapse,hxv]
  · rw [← Matrix.mul_assoc (X*U),collapse,h,Matrix.zero_mul]
  · rw [transpose_mul,hx,hxv]
  · rw [transpose_mul,hv,collapse,h]
  · rw [transpose_mul,hx,← Matrix.mul_assoc,hxv,Matrix.zero_mul]

end

section
variable [Fintype I]

/-- Exchange the last two off-diagonal blocks before transposing.
This yields the two original private transposes in their own slots. -/
theorem exchange (F : Matrix J I ℝ) (b c : Matrix J I ℝ) :
    dbl F F * (off c b)ᵀ - (dbl F F * (off b c)ᵀ)ᵀ =
      off (F*bᵀ - (F*bᵀ)ᵀ) (F*cᵀ - (F*cᵀ)ᵀ) := by
  rw [offTranspose,offTranspose,doMul,doMul,offTranspose]
  simp [off,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]

theorem same (F : Matrix J I ℝ) (a : Matrix J I ℝ) :
    dbl F F * (dbl a a)ᵀ - (dbl F F * (dbl a a)ᵀ)ᵀ =
    dbl (F*aᵀ - (F*aᵀ)ᵀ) (F*aᵀ - (F*aᵀ)ᵀ) := by
  rw [dblTranspose,dd,dblTranspose]
  simp [dbl,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]

theorem offSq (x y : Matrix I I ℝ) :
    trace ((off x y)ᵀ * off x y) = trace (xᵀ*x) + trace (yᵀ*y) := by
  rw [offTranspose,oo,dblTrace,add_comm]

theorem dblSq (x y : Matrix I I ℝ) :
    trace ((dbl x y)ᵀ * dbl x y) = trace (xᵀ*x) + trace (yᵀ*y) := by
  rw [dblTranspose,dd,dblTrace]

/-- One off-diagonal contribution to the first readout. -/
theorem pairedRows (B C : Matrix J I ℝ) (Z T : Matrix I I ℝ) :
    off C B * (off Z Zᵀ + off Tᵀ T) + off B C * (off T Tᵀ + off Zᵀ Z) =
    dbl (B*(Z+Tᵀ)+C*(T+Zᵀ)) (B*(Z+Tᵀ)+C*(T+Zᵀ)) := by
  rw [offAdd,offAdd,oo,oo,dblAdd,add_comm Zᵀ T,add_comm Tᵀ Z,
    add_comm (C * (T+Zᵀ))]

/-- Both diagonal copies of the mixed row sum. -/
theorem fullRows (A B C D : Matrix J I ℝ) (X Y V W Z T : Matrix I I ℝ) :
    let F := A*(X+Y)+D*(V+W)+(B*(Z+Tᵀ)+C*(T+Zᵀ))
    dbl A A * (dbl X Y + dbl Y X) + dbl D D * (dbl V W + dbl W V) +
      (off C B * (off Z Zᵀ + off Tᵀ T) + off B C * (off T Tᵀ + off Zᵀ Z)) =
        dbl F F := by
  rw [pairedRows,dblAdd,dblAdd,dd,dd,dblAdd,dblAdd,add_comm Y X,add_comm W V]

/-- In the forward construction the two off-diagonal factors have
different upper and lower entries. -/
theorem forwardRows (a b c d : Matrix J I ℝ)
    (A B C D E F G H : Matrix I I ℝ)
    (he : Eᵀ = E) (hf : Fᵀ = F) (hg : Gᵀ = G) (hh : Hᵀ = H) :
    let Z := a*(A+B) + d*(C+D) + (b*(E+H) + c*(G+F))
    dbl a a * (dbl A B + dbl B A) + dbl d d * (dbl C D + dbl D C) +
      (off c b * (off E F + (off G H)ᵀ) + off b c * (off G H + (off E F)ᵀ)) =
        dbl Z Z := by
  rw [offTranspose,offTranspose,he,hf,hg,hh,offAdd,offAdd,oo,oo,dblAdd,dblAdd,
    dd,dd,dblAdd,dblAdd,dblAdd,add_comm B A,add_comm D C,add_comm F G,
    add_comm H E,add_comm (c*(G+F))]

end

end
end Cloning.TwoBlocks
