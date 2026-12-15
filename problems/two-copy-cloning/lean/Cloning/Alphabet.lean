import Cloning.Bounds
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Local obstructions to bounded integer inputs

The integer argument works for any matrix with uniformly small
neighborhoods. In the signed incidence application the bound is 61. -/
namespace Cloning.Incidence
noncomputable section
variable {I : Type*} [DecidableEq I]

def grow (N : I → Finset I) (S : Finset I) : ℕ → Finset I
  | 0 => S
  | r+1 => (grow N S r).biUnion N

theorem growth (N : I → Finset I) (S : Finset I) (k : ℕ)
    (h : ∀ i, (N i).card ≤ k) (r : ℕ) :
    (grow N S r).card ≤ S.card * k^r := by
  induction r with
  | zero => simp [grow]
  | succ r ih =>
    rw [grow,pow_succ,← mul_assoc]
    calc
      _ ≤ ∑ i ∈ grow N S r, (N i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ grow N S r, k := Finset.sum_le_sum fun i _ => h i
      _ = (grow N S r).card * k := by simp
      _ ≤ _ := Nat.mul_le_mul_right k ih

private lemma subsetGrowth (N : I → Finset I) (S : Finset I)
    (self : ∀ i, i ∈ N i) (r : ℕ) : S ⊆ grow N S r := by
  induction r with
  | zero => exact fun _ h => h
  | succ r ih =>
    intro i hi
    rw [grow]
    exact Finset.mem_biUnion.mpr ⟨i,ih hi,self i⟩

variable [Fintype I]

/-- Entries outside the r-neighborhood of the failed equations
are divisible by q^(r+1). -/
theorem propagate (H : Matrix I I ℤ) (z : I → ℤ)
    (N : I → Finset I) (self : ∀ i, i ∈ N i)
    (edges : ∀ i j, H i j ≠ 0 → i ∈ N j)
    (p q : ℤ) (cop : IsCoprime q p) (S : Finset I)
    (away : ∀ i, i ∉ S → q * (H.mulVec z) i = p * z i)
    (r : ℕ) : ∀ i, i ∉ grow N S r → q^(r+1) ∣ z i := by
  induction r with
  | zero =>
    intro i hi
    have e := away i hi
    apply (cop.pow_left : IsCoprime (q^(0+1 : ℕ)) p).dvd_of_dvd_mul_left
    rw [← e,pow_one]
    exact dvd_mul_right _ _
  | succ r ih =>
    intro i hi
    have ha : i ∉ S := fun h => hi (subsetGrowth N S self (r+1) h)
    have div : q^(r+1) ∣ (H.mulVec z) i := by
      unfold Matrix.mulVec dotProduct
      apply Finset.dvd_sum
      intro j _
      by_cases h : H i j = 0
      · simp [h]
      have near : j ∉ grow N S r := by
        intro hj
        apply hi
        rw [grow]
        exact Finset.mem_biUnion.mpr ⟨j,hj,edges i j h⟩
      exact dvd_mul_of_dvd_right (ih j near) _
    apply (cop.pow_left : IsCoprime (q^(r+1+1)) p).dvd_of_dvd_mul_left
    rw [← away i ha,pow_succ' _ (r+1)]
    exact mul_dvd_mul_left _ div

/-- At a marked site the integer discrepancy contributes at least
15/(16 q) to the residual in absolute value. -/
theorem marked {q p u v t : ℝ} (hq : 0 < q)
    (h : 1 ≤ |q*u-p*v|) (hsmall : |(q*t-p)*v| ≤ 1/16) :
    15/16 ≤ q * |u-t*v| := by
  have e := abs_add_le (q*(u-t*v)) ((q*t-p)*v)
  rw [show q*(u-t*v)+(q*t-p)*v = q*u-p*v by ring,abs_mul q, abs_of_pos hq] at e
  linarith

theorem neighborhoodWeight {q : ℕ} (hq : 8 ≤ q) (r : ℕ) :
    q^2 * 61^(r+1) ≤ 61 * (q^(r+1))^2 := by
  have b : 61 ≤ q^2 := by nlinarith
  have d := Nat.pow_le_pow_left b r
  calc
    _ = 61 * q^2 * 61^r := by ring
    _ ≤ 61 * q^2 * (q^2)^r := Nat.mul_le_mul_left _ d
    _ = 61 * (q^(r+1))^2 := by rw [← pow_mul,pow_succ q r,pow_mul]; ring

theorem trit (n : ℤ) : n = 37 ∨ 0 ≤ (n-36)*(n-38) := by
  by_cases h : n = 37
  · exact Or.inl h
  right
  rcases show n ≤ 36 ∨ 38 ≤ n by omega with h' | h'
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem onePercent {z n t l : ℝ} (hn : 0 < n)
    (hu : l ≤ 64*(574950002/10^9)) (ht : 36788/1000 * n ≤ t)
    (hc : (74-l)*t ≤ 1368*n+60*z) : z+n < 100*z := by
  have h : 0 ≤ t := by linarith
  linarith only [ht,hc,hn,mul_le_mul_of_nonneg_right hu h]

end
end Cloning.Incidence
