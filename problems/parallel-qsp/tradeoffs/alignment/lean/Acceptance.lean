import Transfer
import Distances

/-!
# Interfaces expressed directly in the original coordinates

The envelopes in these statements range only over the first half of the
integer grid. The Cartesian statement allows zeros on the test interval.
-/

noncomputable section
open Finset Real
namespace Acceptance

theorem ordered_upper {k : ℕ} (hk : 0 < k) (p q : ℕ → ℝ)
    (hp : ∀ i < k, 0 ≤ p i) (hq : ∀ i < k, 0 ≤ q i)
    (op : ∀ i j, i ≤ j → j < k → p j ≤ p i ∧ p i-p j ≤ 1)
    (oq : ∀ i j, i ≤ j → j < k → q j ≤ q i ∧ q i-q j ≤ 1) :
    let S := min (∑ i ∈ range k, p i) (∑ i ∈ range k, q i)
    S - (∑ i ∈ range k, min (p i) (q i)) ≤
      (range (k/2+1)).sup' (nonempty_range_iff.mpr (by omega))
        (fun j => min (j:ℝ) S * (1 - (j:ℝ)/k)) := by
  have a : Alignment.Ordered k p := ⟨hp,op⟩
  have b : Alignment.Ordered k q := ⟨hq,oq⟩
  have h := Alignment.aligned hk a b
  rw [Alignment.E_half hk (le_min (Alignment.total_nonneg a) (Alignment.total_nonneg b))] at h
  exact h

theorem ordered_optimum {k : ℕ} (hk : 0 < k) {S : ℝ} (hS : 0 ≤ S) :
    IsGreatest
      {v : ℝ | ∃ p q : ℕ → ℝ,
        ((∀ i < k, 0 ≤ p i) ∧ (∀ i j, i ≤ j → j < k → p j ≤ p i ∧ p i-p j ≤ 1)) ∧
        ((∀ i < k, 0 ≤ q i) ∧ (∀ i j, i ≤ j → j < k → q j ≤ q i ∧ q i-q j ≤ 1)) ∧
        min (∑ i ∈ range k, p i) (∑ i ∈ range k, q i) ≤ S ∧
        min (∑ i ∈ range k, p i) (∑ i ∈ range k, q i) -
          (∑ i ∈ range k, min (p i) (q i)) = v}
      ((range (k/2+1)).sup' (nonempty_range_iff.mpr (by omega))
        (fun j => min (j:ℝ) S * (1 - (j:ℝ)/k))) := by
  have u := Alignment.optimum hk hS
  rw [Alignment.E_half hk hS] at u
  exact u

theorem nearest_integers {k : ℕ} (hk : 0 < k) {S : ℝ} (hS : 0 ≤ S)
    (h : ⌊S⌋₊ < k/2) :
    (range (k/2+1)).sup' (nonempty_range_iff.mpr (by omega))
        (fun j => min (j:ℝ) S * (1 - (j:ℝ)/k)) =
      max ((⌊S⌋₊:ℝ)*(1-(⌊S⌋₊:ℝ)/k)) (S*(1-((⌊S⌋₊:ℝ)+1)/k)) := by
  have u := Alignment.E_floor hk hS h
  rw [Alignment.E_half hk hS] at u
  simpa only [Alignment.factor,Nat.cast_add,Nat.cast_one] using u

theorem signed_count {k m : ℕ} (hk : 0 < k) (p q : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hspan : ∀ i < k, ∀ j < k, p i-q i-(p j-q j) ≤ T)
    (hc : ((range k).filter (fun i => q i < p i)).card ≤ m) :
    let r := min m (k/2)
    min (∑ i ∈ range k, p i) (∑ i ∈ range k, q i) - (∑ i ∈ range k, min (p i) (q i))
      ≤ (r:ℝ)*(1-(r:ℝ)/k)*T := by
  have u := Alignment.signed_budget (f := p) (g := q) hk hT hspan hc
  rw [Alignment.integer_budget hk m] at u
  exact u

theorem endpoint_product (n : ℕ) (a b : ℕ → ℝ) {T x : ℝ}
    (hT : 4 ≤ T) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    let A (i : ℕ) := (0-a i)^2+(b i)^2
    let B (i : ℕ) := (1-a i)^2+(b i)^2
    let M (i : ℕ) := max (A i) (B i)
    let t (i : ℕ) := √(min (A i) (B i)/M i)
    let w (i : ℕ) := -log (max (t i) (exp (-T)))
    let V := min (∑ i ∈ range n, if A i ≤ B i then w i else 0)
                 (∑ i ∈ range n, if B i ≤ A i then w i else 0)
    let Y := ∑ i ∈ range n, (1-(t i)^2+1/M i)
    let r := min x (1-x)
    (∏ i ∈ range n, √(((x-a i)^2+(b i)^2)/M i)) ≤
       exp (-(Y*r)/4-V*max 0 (1-2*log (1+r/exp (-T))/T)) := by
  simp only [Real.exp_neg,div_inv_eq_mul]
  have u := Alignment.pointwise n a b (T := T) (by linarith only [hT]) hx h1
  simpa only [Alignment.endpointMass,Alignment.leftVote,Alignment.rightVote,Alignment.clip,
    Real.exp_neg] using u

end Acceptance
