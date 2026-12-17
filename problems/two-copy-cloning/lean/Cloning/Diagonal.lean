import Cloning.ResidualPrice
import Cloning.Matching

/-!
# Diagonal subtraction in the ordinary Gram factors

The integer factors, the list of diagonal entries and the individual
pivot evaluations are supplied to external verification programs.
The results below justify finite parts of the comparison and state
the inputs to the final implication explicitly.
-/
namespace Cloning.Diagonal
noncomputable section
open scoped RealInnerProductSpace

def f₁ (a : Fin 3) : ℤ := if a = 0 then 2 else -1
def f₂ (a : Fin 3) : ℤ := if a = 1 then 1 else if a = 2 then -1 else 0
def parity (a b c : Fin 3) : ℤ :=
  if (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) then 1 else -1

/- For each first preimage there are two permutations. Here a,b,c
denote the images of 0,1,2 by the inverse of the relative permutation. -/
set_option maxHeartbeats 900000 in
theorem autocorrelation :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → c ≠ a →
    6 + 6 * parity a b c +
      2 * (f₁ 0 * f₁ a + f₁ 1 * f₁ b + f₁ 2 * f₁ c +
        3 * (f₂ 0 * f₂ a + f₂ 1 * f₂ b + f₂ 2 * f₂ c)) =
        if a = 0 ∧ b = 1 ∧ c = 2 then 36 else 0 := by
  decide

theorem twoSlots {G : Type*} [Fintype G] [DecidableEq G] (o : G)
    (c : Fin 4 → ℝ) (r : Fin 4 → G → ℝ)
    (hr : ∀ g, ∑ i, c i * r i g = if g = o then 36 else 0)
    (w : G → G → ℝ) :
    (∑ g, ∑ h, (∑ i, c i * r i g) * (∑ j, c j * r j h) * w g h) =
      36^2 * w o o := by
  norm_num [hr, ite_mul, mul_ite]

section Matrices
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def form (M : I → I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * (x i * x j)

theorem vectorTest [FiniteDimensional ℝ E] (M : I → I → ℝ)
    (hp : ∀ x, 0 ≤ form M x) (R : I → E) :
    0 ≤ ∑ i, ∑ j, M i j * ⟪R i, R j⟫ := by
  let b := stdOrthonormalBasis ℝ E
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun k _ => hp (fun i => ⟪b k, R i⟫))
  unfold form at h
  rw [Finset.sum_comm] at h
  apply le_trans h
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [← b.sum_inner_mul_inner (R i) (R j)]
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm (b k) (R i)]

theorem subtractDiagonal [DecidableEq I] [FiniteDimensional ℝ E]
    (M : I → I → ℝ) (d : I → ℝ)
    (hp : ∀ x, 0 ≤ form (fun i j => M i j - if i = j then d i else 0) x)
    (R : I → E) :
    ∑ i, d i * ‖R i‖^2 ≤ ∑ i, ∑ j, M i j * ⟪R i, R j⟫ := by
  have h := vectorTest _ hp R
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, real_inner_self_eq_norm_sq] at h
  exact h

def trunc (x : ℝ) : ℝ :=
  if 0 ≤ x then (⌊x⌋ : ℝ) else -(⌊-x⌋ : ℝ)

theorem truncation (x : ℝ) : |trunc x - x| ≤ 1 := by
  unfold trunc
  split
  · rw [abs_le]
    constructor <;> linarith only [Int.floor_le x, Int.lt_floor_add_one x]
  · rw [abs_le]
    constructor <;> linarith only [Int.floor_le (-x), Int.lt_floor_add_one (-x)]

private theorem twoError {e : ℝ} (he : |e| ≤ 1) (u v : ℝ) :
    2*(e*(u*v)) ≤ u^2 + v^2 := by
  have h : e*(u*v) ≤ 1*|u*v| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right he (abs_nonneg (u*v))
  rw [abs_mul] at h
  linarith only [h, sq_nonneg (|u|-|v|), sq_abs u, sq_abs v]

theorem rounding (M R : I → I → ℝ) (bound : ∀ i j, |R i j - M i j| ≤ 1)
    (x : I → ℝ) :
    form R x - (Fintype.card I : ℝ) * (∑ i, x i^2) ≤ form M x := by
  have h : 2 * (form R x - form M x) ≤ ∑ i, ∑ j, (x i^2 + x j^2) := by
    simp only [form, ← Finset.sum_sub_distrib, Finset.mul_sum, ← sub_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      twoError (bound i j) (x i) (x j)
  have hl : (∑ i : I, ∑ j : I, (x i^2 + x j^2)) =
      2*(Fintype.card I : ℝ)*(∑ i, x i^2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith only [h,hl]

theorem schurStep (M R : I → I → ℝ) (v x : I → ℝ) {d : ℝ}
    (hd : 0 < d) (err : ∀ i j, |R i j - (M i j - v i*v j/d)| ≤ 1)
    (next : (Fintype.card I : ℝ) * (∑ i, x i^2) ≤ form R x) (a : ℝ) :
    0 ≤ d*a^2 + 2*a*(∑ i, v i*x i) + form M x := by
  have h := (sub_nonneg.mpr next).trans (rounding _ R err x)
  have hm : form (fun i j => M i j - v i*v j/d) x =
      form M x - (∑ i, v i*x i)^2/d := by
    simp only [form, sub_mul, Finset.sum_sub_distrib]
    congr 1
    rw [sq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hm, sub_nonneg, div_le_iff₀ hd] at h
  apply nonneg_of_mul_nonneg_right _ hd
  linarith only [h, sq_nonneg (d*a+∑ i, v i*x i)]

end Matrices
end
end Cloning.Diagonal

namespace Cloning.Variational
noncomputable section

def diagonalResult : ℝ :=
  24433219335668852547707044310901901/42499999609000000000000000000000000

theorem diagonalBound (p a b A Q S ee ef mm mn em : ℝ)
    (old : p ≤ result) (ht : a+b=1/2)
    (mix : 5198388/1000000 ≤ 16*p-4 → b ≤ 3513/12500)
    (cost : 5198388/1000000 ≤ 16*p-4 → 23*10^18 ≤ A)
    (hs : (23013/10000-4*p)*A ≤ Q)
    (hd : 28307912605991398660608*a + 33235533033344051447808*b ≤ 4*S)
    (hi : 4*D2*p+4*S+4*Q ≤ d0*a+d1*b+ee+ef+mm+mn+em)
    (e : ee ≤ 730698049737579207856*a)
    (f : ef ≤ 184823248664556828620*(a/4))
    (r : mm ≤ 1052708338339804421600*b)
    (s : mn ≤ 218732676792789242524*(b/2))
    (t : em ≤ 739827786642857440944*(17/60*a+15/68*b)) :
    p ≤ diagonalResult := by
  by_cases h : 5198388/1000000 ≤ 16*p-4
  · have hx : 0 ≤ 23013/10000-4*p := by
      unfold result at old
      linarith only [old]
    have l := (mul_le_mul_of_nonneg_left (cost h) hx).trans hs
    unfold D2 d0 d1 at hi
    unfold diagonalResult
    linarith only [hi,ht,mix h,l,e,f,r,s,t,hd]
  · unfold diagonalResult
    linarith only [h]

theorem diagonalStrict :
    diagonalResult < 57489928378/10^11 ∧ diagonalResult < priceResult := by
  norm_num [diagonalResult, priceResult]

end
end Cloning.Variational
