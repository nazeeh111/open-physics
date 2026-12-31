import Thermal

/-! Finite spectral calculation for the low-level filter in walls.tex.
The function C consists of actual raw readings on one arithmetic progression.
The input matrix b contains the weights at the first of those times. -/
namespace YangMills.Filter
noncomputable section
open Finset Real
variable {I : Type*} [Fintype I]

/-- The requested raw operation, followed by squared shifts at all supplied roots. -/
def raw (r : ℝ) (C : ℕ → ℝ) (k : ℕ) :=
  r * C k + C (k+2) - (1+r)*C (k+1)

def sweep (C : ℕ → ℝ) : List ℝ → ℕ → ℝ
  | [], k => C k
  | a :: rs, k => sweep C rs (k+2) - 2*a*sweep C rs (k+1) + a^2*sweep C rs k

def multiplier (x : ℝ) : List ℝ → ℝ
  | [] => 1
  | a :: rs => (x-a)^2 * multiplier x rs

def reading (X b : I → I → ℝ) (k : ℕ) :=
  ∑ i, ∑ j, b i j * (X i j)^k

theorem representation (X b : I → I → ℝ) (r : ℝ) (rs : List ℝ) (k : ℕ) :
    sweep (raw r (reading X b)) rs k =
      ∑ i, ∑ j, b i j * (X i j)^k *
        ((1-X i j)*(r-X i j)*multiplier (X i j) rs) := by
  induction rs generalizing k with
  | nil =>
    simp only [sweep, raw, reading, multiplier, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [pow_add, pow_succ]
    ring
  | cons a rs ih =>
    rw [sweep, ih, ih, ih]
    simp only [multiplier, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [pow_add, pow_succ]
    ring

theorem vanishes {x : ℝ} {rs : List ℝ} (hx : x ∈ rs) : multiplier x rs = 0 := by
  induction rs with
  | nil => simp at hx
  | cons a rs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with h | h
    · simp [h,multiplier]
    · rw [multiplier, ih h, mul_zero]

theorem positive (x : ℝ) (rs : List ℝ) : 0 ≤ multiplier x rs := by
  induction rs with
  | nil => simp [multiplier]
  | cons a rs ih => exact mul_nonneg (sq_nonneg _) ih

theorem unit_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {rs : List ℝ}
    (hr : ∀ z ∈ rs, 0 ≤ z ∧ z ≤ 1) : multiplier x rs ≤ 1 := by
  induction rs with
  | nil => simp [multiplier]
  | cons a rs ih =>
    have h : 0 ≤ a ∧ a ≤ 1 := hr _ (by simp)
    have ha : (x-a)^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-(x-a) by linarith)
        (show 0 ≤ 1+(x-a) by linarith)]
    rw [multiplier]
    exact mul_le_one₀ ha (positive _ _) (ih (fun z hz => hr z (List.mem_cons_of_mem _ hz)))

/-- Where the multiplier can be negative it is at least -1,
and vanishes on low-to-low transitions by construction. -/
lemma one_pair {b m h ei ej : ℝ} (hh : 0 ≤ h) (hm : 0 ≤ m)
    {rs : List ℝ} (hr : ∀ z ∈ rs, 0 ≤ z ∧ z ≤ 1)
    (covers : ei < b → ej < b → ei < ej → exp (-h*(ej-ei)) ∈ rs) :
    -(if b-m < ei then (1:ℝ) else 0) ≤
      (1-exp (-h*(ej-ei))) * (exp (-h*m) - exp (-h*(ej-ei))) *
        multiplier (exp (-h*(ej-ei))) rs := by
  by_cases safe : ej-ei ≤ 0 ∨ m ≤ ej-ei
  · have hp := mul_nonneg (YangMills.Thermal.outside hh hm safe)
      (positive (exp (-h*(ej-ei))) rs)
    exact le_trans (neg_nonpos.mpr (by split <;> norm_num)) hp
  push_neg at safe
  by_cases low : b-m < ei
  · rw [if_pos low]
    let x := exp (-h*(ej-ei))
    have hx : 0 ≤ x := (exp_pos _).le
    have hx' : x ≤ 1 := exp_le_one_iff.mpr (by nlinarith [safe.1])
    have small := unit_bound hx hx' hr
    have ht : (1-x) * (x-exp (-h*m)) ≤ 1 :=
      (mul_le_of_le_one_right (sub_nonneg.mpr hx') (show x-exp (-h*m) ≤ 1 by
        linarith [exp_pos (-h*m)])).trans (by linarith)
    have ans := mul_le_one₀ ht (positive x rs) small
    change -1 ≤ (1-x) * (exp (-h*m)-x) * multiplier x rs
    linarith
  · rw [if_neg low, vanishes (covers (by linarith) (by linarith) (by linarith)),mul_zero,
        neg_zero]

def modes (E : I → ℝ) (h : ℝ) (i j : I) := exp (-h*(E j-E i))

/-- All positive differences of energies below b give admissible roots. -/
def roots (E : I → ℝ) (h b : ℝ) : List ℝ :=
  ((univ : Finset (I × I)).filter
    (fun ij => E ij.1 < b ∧ E ij.2 < b ∧ E ij.1 < E ij.2)).toList.map
    (fun ij => modes E h ij.1 ij.2)

theorem roots_ok (E : I → ℝ) (h b : ℝ) (hh : 0 ≤ h) :
    (∀ z ∈ roots E h b, 0 ≤ z ∧ z ≤ 1) ∧
    (∀ i j, E i < b → E j < b → E i < E j → modes E h i j ∈ roots E h b) := by
  constructor
  · intro z hz
    rw [roots,List.mem_map] at hz
    obtain ⟨ij,hh',rfl⟩ := hz
    rw [Finset.mem_toList, Finset.mem_filter] at hh'
    exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (by nlinarith [hh'.2.2.2])⟩
  · intro i j hi hj hij
    apply List.mem_map.mpr
    exact ⟨(i,j), Finset.mem_toList.mpr (mem_filter.mpr
      ⟨mem_univ _,hi,hj,hij⟩), rfl⟩

/-- A bound by the total first-reading weight on just the high initial rows.
It holds for arbitrary degeneracies, arbitrary nonnegative marked weights and
both directions of energy transfer. -/
theorem filtered (E : I → ℝ) (B : I → I → ℝ) {h m b : ℝ}
    (hh : 0 ≤ h) (hm : 0 ≤ m) (hB : ∀ i j, 0 ≤ B i j) :
    -(∑ i, (if b-m < E i then (1:ℝ) else 0) * ∑ j, B i j) ≤
      sweep (raw (exp (-h*m)) (reading (modes E h) B)) (roots E h b) 0 := by
  obtain ⟨hr,hc⟩ := roots_ok E h b hh
  rw [representation]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, pow_zero, mul_one]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [← neg_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (one_pair hh hm hr (hc i j)) (hB i j)

end
end YangMills.Filter

#print axioms YangMills.Filter.representation
#print axioms YangMills.Filter.vanishes
#print axioms YangMills.Filter.unit_bound
#print axioms YangMills.Filter.one_pair
#print axioms YangMills.Filter.roots_ok
#print axioms YangMills.Filter.filtered
