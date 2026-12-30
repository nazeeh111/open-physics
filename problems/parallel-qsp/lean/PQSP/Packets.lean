import PQSP.Mismatch

/-! Finite estimates for the endpoint groups, the integer loss and the five-root test. -/
noncomputable section
namespace PQSP.Packets
open Finset

/-- In the count prescription the truncated ratio is always feasible. -/
theorem feasible (m k l a b c : ℝ) (kp : 0 < k) (mp : 0 ≤ m)
    (cp : 0 ≤ c) (hi : c ≤ a)
    (p : (l/k-b)*a ≤ m/k) : 0 ≤ m/k + (b-l/k)*c := by
  rcases le_total (l/k) b with h|h
  · exact add_nonneg (div_nonneg mp kp.le) (mul_nonneg (sub_nonneg.mpr h) cp)
  have := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h)
  nlinarith

/-- If larger fractions are rounded up first, residuals span at most one. -/
theorem ordered (a b : ℝ) (p q : Bool) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (order : p = true → q = false → b ≤ a) :
    ((if p then 1 else 0 : ℝ)-a)-((if q then 1 else 0 : ℝ)-b) ≤ 1 := by
  cases p <;> cases q <;> simp_all <;> linarith

/-- The difference of two bin log ratios has just one large coefficient. -/
theorem spread (x y r s z A C : ℝ) (pa : 0 ≤ A)
    (one : s-r ≤ 1) (u : x ≤ z-A*r+C) (v : z-A*s-C ≤ y) :
    x-y ≤ A+2*C := by
  nlinarith [mul_le_mul_of_nonneg_left one pa]

/-- A concave quadratic controls what a displaced peak can gain. -/
theorem gain (x b a u : ℝ) (ha : 0 < a) (p : u ≤ b*x-a*x^2) :
    u ≤ b^2/(4*a) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
  nlinarith [sq_nonneg (b-2*a*x), mul_le_mul_of_nonneg_right p ha.le]

/-- A cut of a finite list accounts for all pair differences. -/
theorem separate {k : ℕ} (x : Fin k → ℝ) (d : Fin k → Bool)
    (L : ℝ) (span : ∀ i j, x i-x j ≤ L) :
    (k:ℝ) * (∑ i, if d i then x i else 0)
        - (∑ i, if d i then (1:ℝ) else 0) * (∑ i, x i) ≤
      (∑ i, if d i then (1:ℝ) else 0) *
        ((k:ℝ) - ∑ i, if d i then (1:ℝ) else 0) * L := by
  let w : Fin k → ℝ := fun i => if d i then 1 else 0
  have right (i j : Fin k) : w i*(1-w j)*(x i-x j) ≤ w i*(1-w j)*L := by
    apply mul_le_mul_of_nonneg_left (span i j)
    unfold w
    split_ifs <;> norm_num
  have h := Finset.sum_le_sum (s:=univ) (fun i _ =>
    Finset.sum_le_sum (s:=univ) (fun j _ => right i j))
  have rep : (∑ i, if d i then x i else 0) = ∑ i, w i*x i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [w]
  rw [rep]
  have id (i j : Fin k) :
      w i*(1-w j)*(x i-x j) =
       w i*x i * 1 - w i*x i*w j - w i*x j + w i*(w j*x j) := by ring
  have id' (i j : Fin k) :
      w i*(1-w j)*L = w i*L*1 - w i*L*w j := by ring
  simp only [id,id',sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have scale : (∑ i, (k:ℝ)*w i*x i) = (k:ℝ)*∑ i, w i*x i := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => mul_assoc _ _ _)
  rw [scale] at h
  change (k:ℝ)*(∑ i,w i*x i)-(∑ i,w i)*(∑ i,x i) ≤
    (∑ i,w i)*((k:ℝ)-∑ i,w i)*L
  linarith

/-- Across integers a single line bounds the positive part from below. -/
theorem secant (h a : ℤ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    p*((h:ℝ)+1-a) ≤ max ((h:ℝ)+p-a) 0 := by
  by_cases ha : h < a
  · have lt : (h:ℝ)+1 ≤ a := by exact_mod_cast Int.add_one_le_of_lt ha
    exact (mul_nonpos_of_nonneg_of_nonpos hp.1 (sub_nonpos.mpr lt)).trans (le_max_right _ _)
  have ge : (a:ℝ) ≤ h := by exact_mod_cast le_of_not_gt ha
  apply le_trans _ (le_max_left _ _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr ge)]

/-- The integer obstruction for k bins, with p the fractional part of the mean. -/
theorem deficit {k : ℕ} (a : Fin k → ℤ) (h : ℤ) (p : ℝ)
    (hp : 0 ≤ p ∧ p ≤ 1) (tot : ∑ i, (a i:ℝ) = (k:ℝ)*((h:ℝ)+p)) :
    (k:ℝ)*p*(1-p) ≤ ∑ i, max ((h:ℝ)+p-a i) 0 := by
  have q := sum_le_sum (s:=univ) (fun i _ => secant h (a i) p hp)
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,tot] at q
  linarith

/-- The proof may choose either of two competitors. -/
theorem choose (u v c : ℝ) (pos : 0 ≤ c)
    (test : u*v ≤ c*c) : min u v ≤ c := by
  by_contra! t
  have x := (lt_min_iff.mp t).1
  have y := (lt_min_iff.mp t).2
  nlinarith [mul_lt_mul_of_pos_left y (pos.trans_lt x),mul_le_mul_of_nonneg_right x.le pos]

/-- The two singleton bounds give a strict inequality in the 3+2 case. -/
theorem singletons (x y : ℝ) (px : 0 ≤ x) (ux : x ≤ 23/10) (uy : y ≤ 217/100) :
    x*y < 5 := by
  nlinarith [mul_le_mul_of_nonneg_left uy px]

end PQSP.Packets
