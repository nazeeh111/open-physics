import Cloning.Schmidt

/-!
Auxiliary inequalities for the centered moment proof. The certificate
expansion and the lift from the quantum game are external.
-/

namespace Cloning.Centered
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Centering on the whole positive support gives the squared distance
to the best constant vector on that support. -/
theorem dispersion (x : ι → ℝ) (c : ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hc : ∑ i, x i = Fintype.card ι * c) :
    (∑ i, (x i - c) ^ 2) = 1 - Fintype.card ι * c ^ 2 ∧
    ∀ t : ℝ, ∑ i, (x i - c) ^ 2 ≤ ∑ i, (x i - t) ^ 2 := by
  have form (t : ℝ) :
      ∑ i, (x i - t) ^ 2 = 1 + (Fintype.card ι : ℝ) * (t ^ 2 - 2*c*t) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hx, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  constructor
  · rw [form]
    ring
  intro t
  rw [form, form]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) (sq_nonneg (t-c))]

/-- Bounds for the two nonconstant single-index weights. -/
theorem weights (x : ι → ℝ) (c : ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hc : ∑ i, x i = Fintype.card ι * c) :
    (∑ _i : ι, c ^ 2) ≤ 1 ∧ (∑ i, (6*(x i-c)) ^ 2) ≤ 36 := by
  have h := (dispersion x c hx hc).1
  have h1 : 0 ≤ ∑ i, (x i-c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith only [h,h1]
  simp only [mul_pow, ← Finset.mul_sum, h]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) (sq_nonneg c)]

/-- The two endpoints of a ratio interval determine the common
midpoint and half-width in the second certificate. -/
theorem radius {a b x : ℝ} (ha : 0 < a) (hab : b ≤ (17/12)*a)
    (lo : a ≤ x) (hi : x ≤ b) :
    |x - (a+b)/2| ≤ (5/29) * ((a+b)/2) ∧ 0 < (a+b)/2 := by
  rw [abs_le]
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- One moment with two signed, possibly different weights.
The repeated-index case is handled separately below. -/
theorem entry (u v : ι → ℝ) (A B : ι → ι → ℝ) (R : ℝ)
    (hu : ∑ i, u i ^ 2 ≤ R) (hv : ∑ j, v j ^ 2 ≤ R)
    (ar : ∀ i, ∑ j, A i j ^ 2 ≤ 1) (bc : ∀ j, ∑ i, B i j ^ 2 ≤ 1) :
    |∑ i, ∑ j, u i * v j * A i j * B i j| ≤ R := by
  have ha : ∑ i, ∑ j, (u i * A i j) ^ 2 ≤ R := by
    refine le_trans ?_ hu
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (ar i)
  have hb : ∑ i, ∑ j, (v j * B i j) ^ 2 ≤ R := by
    rw [Finset.sum_comm]
    refine le_trans ?_ hv
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (bc j)
  rw [abs_le]
  have test (s : ℝ) (hs : s ^ 2 = 1) :
      2*s*(∑ i, ∑ j, u i * v j * A i j * B i j) ≤
      ∑ i, ∑ j, ((u i * A i j) ^ 2 + (v j * B i j) ^ 2) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have e : (s * (u i * A i j))^2 = (u i * A i j)^2 := by rw [mul_pow,hs,one_mul]
    linarith only [sq_nonneg (s * (u i * A i j) - v j * B i j), e]
  have h := test 1 (by norm_num)
  have k := test (-1) (by norm_num)
  simp only [Finset.sum_add_distrib] at h k
  constructor <;> linarith only [h,k,ha,hb]

/-- For a repeated index weight, use only the row estimates.
Transposing both arrays gives the column version. -/
theorem rowEntry (u : ι → ℝ) (A B : ι → ι → ℝ) (R : ℝ)
    (hu : ∑ i, u i ^ 2 ≤ R) (ar : ∀ i, ∑ j, A i j ^ 2 ≤ 1)
    (br : ∀ i, ∑ j, B i j ^ 2 ≤ 1) :
    |∑ i, ∑ j, u i ^ 2 * (A i j * B i j)| ≤ R := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hu)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Schmidt.gramEntry _ _ (ar i) (br i))

/-- Reshuffling with two different weights, needed for the off-diagonal
blocks between the two features. -/
theorem reshuffle {α β : Type*} [Fintype α] [Fintype β]
    (x y : ι → ℝ) (A C : α → ι → ℝ) (B D : β → ι → ℝ) :
    (∑ a, ∑ b, (∑ i, x i * A a i * B b i) * (∑ j, y j * C a j * D b j)) =
    ∑ i, ∑ j, x i * y j * (∑ a, A a i * C a j) * (∑ b, B b i * D b j) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Every centered ratio moment is bounded at the claimed scale. -/
theorem window (x : ι → ℝ) (c : ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hc : 0 < c)
    (diam : ∀ i, |x i - c| ≤ (5/29)*c) :
    (∑ _i : ι, c ^ 2) ≤ ((29:ℝ)/24)^2 ∧
    (∑ i, ((29:ℝ)/5 * (x i-c)) ^ 2) ≤ ((29:ℝ)/24)^2 := by
  have hu : (∑ _i : ι, c ^ 2) ≤ ((29:ℝ)/24)^2 := by
    calc
      _ ≤ ∑ i, (((29:ℝ)/24)*x i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hl := (abs_le.mp (diam i)).1
        exact pow_le_pow_left₀ hc.le (by linarith) 2
      _ = _ := by simp only [mul_pow, ← Finset.mul_sum, hx, mul_one]
  refine ⟨hu, le_trans ?_ hu⟩
  apply Finset.sum_le_sum
  intro i _
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (29:ℝ)/5)]
  linarith only [diam i]


/-- An arbitrary polynomial combination of the rows gives a nonnegative
form, including after multiplication by a nonnegative weight. -/
theorem weightedGram (p : ι → ι → ℝ) (W : κ → ι → ι → ℝ)
    (c : κ → ℝ) (hp : ∀ i j, 0 ≤ p i j) :
    0 ≤ ∑ i, ∑ j, p i j * (∑ a, c a * W a i j) ^ 2 :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hp i j) (sq_nonneg _)

/-- The slice argument may be applied separately to each column. -/
theorem slice (p : ι → ℝ) (V W : ι → κ → ℝ)
    (hp : ∀ j, 0 ≤ p j)
    (bound : ∀ j, ∑ i, V j i ^ 2 ≤ ∑ i, W j i ^ 2) :
    0 ≤ ∑ j, p j * ((∑ i, W j i ^ 2) - ∑ i, V j i ^ 2) :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (sub_nonneg.mpr (bound j))

theorem residual (v e : ι → ℝ) (p q b r M : ℝ)
    (hm : 0 ≤ M) (hq : 0 ≤ q) (hv : ∀ i, |v i| ≤ M)
    (he : ∑ i, |e i| ≤ r) (id : p-b+q = ∑ i, e i*v i) :
    p ≤ b+r*M := by
  have h : ∑ i, e i*v i ≤ (∑ i, |e i|)*M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
  linarith only [h, hq, id, mul_le_mul_of_nonneg_right he hm]

/-- These are the exact two residuals from the pivot elimination. -/
theorem thresholds (e : ℝ) (he : e ≤ 4/625) :
    519701641/10^8 + ((29:ℝ)/24)^2 *
      (39988916999950938835962638220397/392847665670000000000000000000000000000) <
      64963/12500 ∧
    519315689/10^8 + 36 *
      (416055896941367732949669799/93631712400000000000000000000000000) +
      (3/5)*e < 5197/1000 := by
  constructor
  · norm_num
  · linarith only [he]

theorem compare {s : ℝ} (h : Cloning.Root s) :
    ((5197:ℝ)/1000+4)/16 < ((64963:ℝ)/12500+4)/16 ∧
    ((64963:ℝ)/12500+4)/16 < (s+4)/16 := by
  have hv : Cloning.poly (64963/12500) < 0 := by norm_num [Cloning.poly]
  refine ⟨by norm_num, ?_⟩
  by_contra! hbad
  have he : s ≤ 64963/12500 := by linarith
  rcases he.eq_or_lt with he|he
  · rw [← he,h.zero] at hv
    exact (lt_irrefl _ hv)
  · linarith only [poly_strict (by linarith [h.lo]) he, hv, h.zero]

end
end Cloning.Centered
