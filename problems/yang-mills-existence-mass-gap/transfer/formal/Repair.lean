import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local replacement of a finite Gibbs law and iteration over nested
regions. The event cost H is paid once for the entire sequence. -/
noncomputable section
open Finset Real
namespace YangMills.Repair

variable {ι : Type*}

/-- A product prior on a finite replacement region at fixed exterior.
D is the gain in the exponent. The trial set b need only have enough
prior mass for the stated comparison. -/
theorem trial (a b : Finset ι) (p E D : ι → ℝ) (v : ℝ)
    (hp : ∀ x ∈ a, 0 ≤ p x) (hp' : ∀ y ∈ b, 0 ≤ p y)
    (one : ∑ x ∈ a, p x = 1)
    (vol : exp v ≤ ∑ y ∈ b, p y)
    (cmp : ∀ x ∈ a, ∀ y ∈ b, D x - E x ≤ v - E y) :
    ∑ x ∈ a, p x * exp (D x - E x) ≤ ∑ y ∈ b, p y * exp (-E y) := by
  let N := ∑ y ∈ b, p y * exp (-E y)
  have h (x : ι) (hx : x ∈ a) : exp (D x - E x) ≤ N := by
    apply le_of_mul_le_mul_left _ (exp_pos v)
    calc
      exp v * exp (D x - E x) ≤ (∑ y ∈ b, p y) * exp (D x - E x) :=
        mul_le_mul_of_nonneg_right vol (exp_pos _).le
      _ ≤ exp v * N := by
        unfold N
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy => ?_
        rw [mul_left_comm (exp v) (p y), ← exp_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (by simpa only [sub_eq_add_neg] using cmp x hx y hy)) (hp' y hy)
  calc
    _ ≤ ∑ x ∈ a, p x * N := Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (h x hx) (hp x hx)
    _ = _ := by rw [← Finset.sum_mul, one, one_mul]

/-- Weights on one event normalized to sum to one. H is minus the
logarithm of its probability. The moment bound on the event suffices. -/
theorem tilt (a : Finset ι) (p D : ι → ℝ) (H : ℝ)
    (hp : ∀ x ∈ a, 0 ≤ p x) (one : ∑ x ∈ a, p x = 1)
    (mg : ∑ x ∈ a, p x * exp (D x) ≤ exp H) :
    ∑ x ∈ a, p x * D x ≤ H := by
  have h : (∑ x ∈ a, p x * (D x - H + 1)) ≤ 1 := by
    calc
      _ ≤ ∑ x ∈ a, p x * exp (D x - H) := Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (add_one_le_exp (D x - H)) (hp x hx)
      _ = (∑ x ∈ a, p x * exp (D x)) / exp H := by
        simp only [exp_sub,← mul_div_assoc, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
      _ ≤ 1 := (div_le_one (exp_pos H)).mpr mg
  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, one] at h
  linarith only [h]

/-- Pointwise repair comparing the old energy on the enlarged set
with the cost of a new interior. Logs include the trial volume. -/
theorem compare (inner outer new C R v : ℝ)
    (price : new ≤ C*(outer-inner) + R + v) (ringcost : inner ≤ outer) :
    inner - C*(outer-inner) - R - outer ≤ v - new := by
  linarith only [price,ringcost]

theorem step (a : Finset ι) (p x y : ι → ℝ) (H C R : ℝ)
    (hp : ∀ i ∈ a, 0 ≤ p i) (one : ∑ i ∈ a, p i = 1)
    (mg : ∑ i ∈ a, p i * exp (x i - C * (y i - x i) - R) ≤ exp H) :
    (1+C) * ((∑ i ∈ a, p i * x i) - H) ≤
      C * ((∑ i ∈ a, p i * y i) - H) + R := by
  have h := tilt a p (fun i => x i - C * (y i - x i) - R) H hp one mg
  simp only [mul_sub, mul_left_comm (p _) C, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, one] at h
  linarith only [h]

theorem outward (s B R : ℕ → ℝ) (H C q : ℝ) (n : ℕ)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (id : (1+C)*q = C)
    (repair : ∀ i < n, (1+C)*(s i-H) ≤ C*(s (i+1)-H)+R i)
    (major : ∀ i < n, C * B (i+1) + R i ≤ (1+C) * B i) :
    s 0 - H - B 0 ≤ q^n * (s n - H - B n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : s n - H - B n ≤ q * (s (n+1) - H - B (n+1)) := by
      apply le_of_mul_le_mul_left _ (show 0 < 1 + C by linarith only [hc])
      rw [← mul_assoc, id]
      linarith only [repair n (by omega),major n (by omega)]
    rw [pow_succ,mul_assoc]
    exact (ih (fun i hi => repair i (by omega)) (fun i hi => major i (by omega))).trans
      (mul_le_mul_of_nonneg_left h (pow_nonneg hq _))

theorem quartic (x C K R : ℝ) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hx : 1 ≤ x) (margin : 30 * C ≤ x) (cost : R ≤ K*x^4) :
    C*(2*K*(x+1)^4) + R ≤ (1+C)*(2*K*x^4) := by
  have hn : 0 ≤ x := by linarith only [hx]
  have h2 : x ≤ x^2 := by nlinarith only [hx]
  have h3 : x^2 ≤ x^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right h2 hn]
  have change : (x+1)^4 - x^4 ≤ 15*x^3 := by linarith only [hx,h2,h3]
  linarith only [mul_le_mul_of_nonneg_left change (mul_nonneg hk hc),
    mul_le_mul_of_nonneg_right margin (mul_nonneg hk (pow_nonneg hn 3)), cost]

theorem event (a : Finset ι) (p : ι → ℝ) (E : ℕ → ι → ℝ) (R : ℕ → ℝ)
    (n : ℕ) (H C q A K L U : ℝ)
    (hp : ∀ i ∈ a, 0 ≤ p i) (one : ∑ i ∈ a, p i = 1)
    (hc : 0 ≤ C) (hq : 0 ≤ q) (id : (1+C)*q = C)
    (hk : 0 ≤ K) (ha : 1 ≤ A) (margin : 30*C ≤ A)
    (cost : ∀ j < n, R j ≤ K*(A+(j:ℝ))^4)
    (mg : ∀ j < n, ∑ i ∈ a, p i *
      exp (E j i - C * (E (j+1) i - E j i) - R j) ≤ exp H)
    (low : L ≤ ∑ i ∈ a, p i * E 0 i)
    (high : (∑ i ∈ a, p i * E n i) ≤ U) (hh : 0 ≤ H) :
    L ≤ H + 2*K*A^4 + q^n*U := by
  let s (j : ℕ) := ∑ i ∈ a, p i * E j i
  let B (j : ℕ) := 2*K*(A+(j:ℝ))^4
  have hd (j : ℕ) (hj : j < n) : C*B (j+1) + R j ≤ (1+C)*B j := by
    unfold B
    rw [Nat.cast_add,Nat.cast_one,← add_assoc A]
    have hj0 : 0 ≤ (j:ℝ) := by positivity
    exact quartic _ _ _ _ hc hk (by linarith only [ha,hj0])
      (by linarith only [margin,hj0]) (cost j hj)
  have h := outward s B R H C q n hc hq id (fun j hj =>
    step a p (E j) (E (j+1)) H C (R j) hp one (mg j hj)) hd
  have hb : B 0 = 2*K*A^4 := by simp [B]
  rw [hb] at h
  have hn : 0 ≤ B n := by unfold B; positivity
  have hi : s n - H - B n ≤ U := by
    change s n ≤ U at high
    linarith only [hh, hn, high]
  change L ≤ s 0 at low
  linarith only [low,h,mul_le_mul_of_nonneg_left hi (pow_nonneg hq n)]

#print axioms trial
#print axioms tilt
#print axioms compare
#print axioms step
#print axioms outward
#print axioms quartic
#print axioms event
end YangMills.Repair
