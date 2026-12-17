import CQC.Measurement

/-! Shannon and spectral entropy in nats, and a finite ensemble bound in
bits. Conditional eigenvalues include the mass of the classical label.
The reference basis can be arbitrary. Taking an eigenbasis of the average
state gives the usual Holevo bound. -/

noncomputable section
namespace CQC.Entropy
open Finset
open scoped InnerProductSpace ComplexConjugate

variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def entropy (p : I → ℝ) : ℝ := -∑ i, p i * Real.log (p i)

def bits (p : I → ℝ) : ℝ := entropy p / Real.log 2

def firstMarg (p : J → I → ℝ) (j : J) : ℝ := ∑ i, p j i
def secondMarg (p : J → I → ℝ) (i : I) : ℝ := ∑ j, p j i

def information (p : J → I → ℝ) : ℝ :=
  entropy (firstMarg p) + entropy (secondMarg p) - ∑ j, entropy (p j)

def mutualBits (p : J → I → ℝ) : ℝ := information p / Real.log 2

/-- Entropy sum of the blocks minus entropy of their traces. For a
normalized joint state this is the weighted conditional entropy. -/
def conditionalBits (l : J → A → ℝ) : ℝ :=
  (∑ j, entropy (l j)) / Real.log 2 - bits (firstMarg l)

theorem classical_nonneg {p q : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, p i ≠ 0 → 0 < q i) (ht : ∑ i, p i = ∑ i, q i) :
    0 ≤ classicalD p q := by
  calc
    0 = ∑ i, p i - ∑ i, q i := by rw [ht, sub_self]
    _ = ∑ i, (p i - q i) := sum_sub_distrib.symm
    _ ≤ _ := by
      unfold classicalD
      apply sum_le_sum
      intro i _
      by_cases h : p i = 0
      · simpa [h] using hq i
      have h1 := lt_of_le_of_ne (hp i) (Ne.symm h)
      have h2 := hs i h
      have hm := Real.log_le_sub_one_of_pos (div_pos h2 h1)
      rw [Real.log_div h2.ne' h1.ne'] at hm
      have he := mul_le_mul_of_nonneg_left hm h1.le
      rw [mul_sub (p i) (q i / p i), mul_div_cancel₀ _ h] at he
      linarith

private theorem information_le {p : J → I → ℝ} {q : I → ℝ}
    (hn : 0 ≤ classicalD (secondMarg p) q) :
    information p ≤ entropy (firstMarg p) + ∑ j, classicalD (p j) q := by
  have h : ∑ j, ∑ i, p j i * Real.log (q i) = ∑ i, secondMarg p i * Real.log (q i) := by
    rw [sum_comm]
    simp only [secondMarg,sum_mul]
  unfold information entropy
  simp only [classicalD, mul_sub, sum_sub_distrib, sum_neg_distrib] at hn ⊢
  rw [h]
  linarith only [hn]

def table (Q : OrthonormalBasis I ℂ E) (u : J → A → E) (l : J → A → ℝ)
    (j : J) (i : I) : ℝ := born Q (u j) (l j) i

def avgDiag (V : OrthonormalBasis B ℂ E) (u : J → A → E) (l : J → A → ℝ) (b : B) : ℝ :=
  ∑ j, born V (u j) (l j) b

omit [Fintype J] in
theorem table_first (Q : OrthonormalBasis I ℂ E) {u : J → A → E}
    (hu : ∀ j, Orthonormal ℂ (u j)) (l : J → A → ℝ) :
    firstMarg (table Q u l) = firstMarg l := by
  funext j
  exact born_sum Q (hu j) (l j)

theorem avg_support (V : OrthonormalBasis B ℂ E)
    (u : J → A → E) {l : J → A → ℝ} (hl : ∀ j a, 0 ≤ l j a) (j : J) :
    Supported (u j) V (l j) (avgDiag V u l) := by
  intro a b ha hb
  have h1 : 0 < l j a := lt_of_le_of_ne (hl j a) (Ne.symm ha)
  have h2 : 0 < ‖⟪V b, u j a⟫_ℂ‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  refine lt_of_lt_of_le (mul_pos h1 h2) ?_
  refine le_trans ?_ (single_le_sum
    (f := fun k => born V (u k) (l k) b)
    (fun k _ => born_nonneg V _ (hl k) b) (mem_univ j))
  exact single_le_sum (f := fun k => l j k * ‖⟪V b,u j k⟫_ℂ‖^2)
    (fun k _ => mul_nonneg (hl j k) (sq_nonneg _)) (mem_univ a)

theorem holevo (Q : OrthonormalBasis I ℂ E) (V : OrthonormalBasis B ℂ E)
    {u : J → A → E} (hu : ∀ j, Orthonormal ℂ (u j))
    {l : J → A → ℝ} (hl : ∀ j a, 0 ≤ l j a) :
    mutualBits (table Q u l) ≤ bits (avgDiag V u l) - conditionalBits l := by
  let m := avgDiag V u l
  let p := table Q u l
  let q := born Q V m
  have hm : ∀ b, 0 ≤ m b := fun b => sum_nonneg fun j _ => born_nonneg V _ (hl j) b
  have hp : ∀ i, 0 ≤ secondMarg p i := fun i => sum_nonneg fun j _ =>
    born_nonneg Q _ (hl j) i
  have hs : ∀ i, secondMarg p i ≠ 0 → 0 < q i := by
    intro i hi
    by_contra h
    apply hi
    apply sum_eq_zero
    intro j _
    by_contra hj
    exact h (measured_support Q hm (avg_support V u hl j) i hj)
  have ht : ∑ i, secondMarg p i = ∑ i, q i := by
    rw [show ∑ i, q i = ∑ b, m b from born_sum Q V.orthonormal m]
    unfold secondMarg p table m avgDiag
    rw [sum_comm, sum_comm (s := (univ : Finset B))]
    simp only [born_sum Q (hu _),born_sum V (hu _)]
  have h1 := information_le (classical_nonneg hp (born_nonneg Q V hm) hs ht)
  have h2 : ∑ j, classicalD (p j) q ≤ ∑ j, quantumD (u j) V (l j) m :=
    sum_le_sum fun j _ => measurement_dpi Q (hu j) V (hl j) hm (avg_support V u hl j)
  have he : (∑ j, quantumD (u j) V (l j) m) =
      entropy m - ∑ j, entropy (l j) := by
    have h : (∑ j, ∑ b, born V (u j) (l j) b * Real.log (m b)) =
        ∑ b, m b * Real.log (m b) := by
      rw [sum_comm]
      simp only [← sum_mul]
      rfl
    simp only [quantumD,entropy,sum_sub_distrib,sum_neg_distrib]
    rw [h]
    ring
  rw [he] at h2
  rw [show firstMarg p = firstMarg l from table_first Q hu l] at h1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change information p / Real.log 2 ≤ entropy m / Real.log 2 -
    ((∑ j, entropy (l j)) / Real.log 2 - entropy (firstMarg l) / Real.log 2)
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [h1,h2]) hlog.le

end CQC.Entropy
