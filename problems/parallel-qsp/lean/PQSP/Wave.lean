import PQSP.SumFree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Finite spectral price checks. The trace comparison uses the full set
of three eigenvalues. The circle graph argument allows arbitrarily large
integer subset sums. Neither statement needs an upper cutoff on words. -/

noncomputable section
namespace PQSP.Wave
open Finset Set MeasureTheory intervalIntegral

/-- A small analytic residual gives an exact contraction after the quadratic damping. -/
theorem damp (a c v : ℝ) (an : 0 ≤ a) (al : a ≤ 1) (hv : |v| ≤ 1)
    (hc : |c-v| ≤ a) :
    |(1-a)*c| ≤ 1 ∧ |(1-a)*c-v| ≤ 2*a := by
  have h : |c| ≤ 1+a := by
    calc
      |c| = |(c-v)+v| := by ring_nf
      _ ≤ |c-v| + |v| := abs_add_le _ _
      _ ≤ 1+a := by linarith
  have ha : 0 ≤ 1-a := by linarith
  constructor
  · rw [abs_mul, abs_of_nonneg ha]
    nlinarith [mul_le_mul_of_nonneg_left h ha]
  · rw [show (1-a)*c-v = (1-a)*(c-v)-a*v by ring]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg an]
    nlinarith [mul_le_mul_of_nonneg_left hc ha, mul_le_mul_of_nonneg_left hv an]

/-- Averaging over the two remaining nonnegative eigenvalues. -/
theorem average (g : ℝ → ℝ) (hg : Continuous g) (δ x : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (bound : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 →
      |g a+g b+g (1-a-b)| ≤ δ) :
    |(1-x)*g x + 2*(∫ t in (0:ℝ)..(1-x), g t)| ≤ δ*(1-x) := by
  have hi : 0 ≤ 1-x := by linarith
  have e := norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1-x)
    (f := fun t => g x+g t+g (1-x-t)) (C := δ) (by
      intro t ht
      rw [uIoc_of_le hi] at ht
      rw [Real.norm_eq_abs]
      exact bound x t hx ht.1.le (by linarith [ht.2]))
  have hv : Continuous (fun t : ℝ => g (1-x-t)) :=
    hg.comp (continuous_const.sub continuous_id)
  have hu : Continuous (fun t : ℝ => g x+g t) := continuous_const.add hg
  rw [integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
      integral_add (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_comp_sub_left g (1-x),
      sub_self, Real.norm_eq_abs] at e
  simp only [sub_zero, abs_of_nonneg hi] at e
  convert e using 2
  ring

/-- The paired part of the interval between x and 1-x, in either order. -/
theorem reflected (g : ℝ → ℝ) (hg : Continuous g) (δ x : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (pair : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |g t+g (1-t)| ≤ δ) :
    |2*(∫ t in x..(1-x), g t)| ≤ δ*|1-2*x| := by
  have e := norm_integral_le_of_norm_le_const (a := x) (b := 1-x)
    (f := fun t => g t+g (1-t)) (C := δ) (by
      intro t ht
      rw [Real.norm_eq_abs]
      have h0 : 0 ≤ min x (1-x) := le_min hx (by linarith)
      have h1 : max x (1-x) ≤ 1 := max_le hx1 (by linarith)
      exact pair t (le_trans h0 ht.1.le) (le_trans ht.2 h1))
  have hv : Continuous (fun t : ℝ => g (1-t)) :=
    hg.comp (continuous_const.sub continuous_id)
  rw [integral_add (hg.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    integral_comp_sub_left g 1, sub_sub_cancel,
    Real.norm_eq_abs, ← two_mul, show 1-x-x=1-2*x by ring] at e
  exact e

/-- Every continuous pointwise contribution with zero value at zero and
uniform three-eigenvalue bias has this explicit scalar envelope. -/
theorem three (g : ℝ → ℝ) (hg : Continuous g) (zero : g 0 = 0) (δ x : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (bound : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b ≤ 1 →
      |g a+g b+g (1-a-b)| ≤ δ) :
    |g x| ≤ δ*(1+x+|1-2*x|) := by
  have pair : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |g t+g (1-t)| ≤ δ := by
    intro t a b
    simpa [zero] using bound t 0 a le_rfl (by linarith)
  have e := abs_le.mp (average g hg δ x hx hx1 bound)
  have d := average g hg δ (1-x) (by linarith) (by linarith) bound
  rw [sub_sub_cancel, abs_le] at d
  have c := reflected g hg δ x hx hx1 pair
  rw [← integral_interval_sub_left (hg.intervalIntegrable 0 (1-x))
      (hg.intervalIntegrable 0 x), abs_le] at c
  have p := mul_le_mul_of_nonneg_left (pair x hx hx1) hx
  rw [← abs_of_nonneg hx, ← abs_mul, abs_le, abs_of_nonneg hx] at p
  rw [abs_le]
  constructor <;> nlinarith [e.1,e.2,d.1,d.2,c.1,c.2,p.1,p.2]

/-- The envelope used by the finite certificate. -/
theorem fee (x y δ : ℝ) (hx : 0 < x) (hd : 0 ≤ δ)
    (h : |x*y| ≤ δ*(1+x+|1-2*x|)) :
    |y| ≤ δ * max (2/x-1) 3 := by
  rw [abs_mul, abs_of_pos hx] at h
  apply le_of_mul_le_mul_left _ hx
  rcases le_total (2*x) 1 with h0|h1
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-2*x)] at h
    calc
      x * |y| ≤ δ * (1+x+(1-2*x)) := h
      _ = x * (δ * (2/x-1)) := by
        rw [mul_left_comm, mul_sub, mul_div_cancel₀ _ hx.ne']
        ring
      _ ≤ x * (δ * max (2/x-1) 3) := by gcongr; exact le_max_left _ _
  · rw [abs_of_nonpos (by linarith : 1-2*x ≤ 0)] at h
    calc
      x * |y| ≤ δ * (1+x+ -(1-2*x)) := h
      _ = x * (δ * 3) := by ring
      _ ≤ x * (δ * max (2/x-1) 3) := by gcongr; exact le_max_right _ _

/-- Membership of a residue difference in a symmetric high band. -/
def Near (N s a b : ℤ) : Prop :=
  ∃ j : ℤ, s < 2*|a-b+j*N| ∧ |a-b+j*N| ≤ s

theorem symmetry (N s a b : ℤ) : Near N s a b ↔ Near N s b a := by
  constructor
  · rintro ⟨j,h⟩
    refine ⟨-j,?_⟩
    rwa [show b-a + -j*N = -(a-b+j*N) by ring, abs_neg]
  · rintro ⟨j,h⟩
    refine ⟨-j,?_⟩
    rwa [show a-b + -j*N = -(b-a+j*N) by ring, abs_neg]

theorem no_triangle (N s a b c : ℤ) (hs : 0 ≤ s) (wide : 3*s < N)
    (ab : Near N s a b) (bc : Near N s b c) : ¬ Near N s a c := by
  obtain ⟨i,hi,hu⟩ := ab
  obtain ⟨j,hj,hv⟩ := bc
  rintro ⟨k,hk,hw⟩
  have identity : (i+j-k)*N=(a-b+i*N)+(b-c+j*N)-(a-c+k*N) := by ring
  have pos : 0 ≤ N := (mul_nonneg (by norm_num : (0:ℤ) ≤ 3) hs).trans wide.le
  rw [abs_le] at hu hv hw
  have zero : i+j-k=0 := by
    rcases lt_trichotomy (i+j-k) 0 with h|h|h
    · have hh := mul_le_mul_of_nonneg_right (show i+j-k ≤ -1 by omega) pos
      omega
    · exact h
    · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ i+j-k by omega) pos
      omega
  rw [zero,zero_mul] at identity
  have signs (u : ℤ) (h : s < 2*|u|) : s < 2*u ∨ 2*u < -s := by
    rcases le_total 0 u with h0|h0
    · rw [abs_of_nonneg h0] at h
      exact Or.inl h
    · rw [abs_of_nonpos h0] at h
      omega
  have zi := signs _ hi
  have zj := signs _ hj
  have zk := signs _ hk
  omega

/-- No restriction on the magnitude or distinctness of the subset sums. -/
theorem half {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (X : ι → ℤ) (N s : ℤ) (hs : 0 ≤ s)
    (wide : 3*s < N) [DecidableRel (Near N s)] :
    (∑ i, p i * ∑ j, p j * (if Near N s (X i) (X j) then 1 else 0)) ≤ 1/2 := by
  apply PQSP.triangle_mass p hp mass (fun i j => if Near N s (X i) (X j) then 1 else 0)
  · intro i j
    exact if_congr (symmetry N s (X i) (X j)) rfl rfl
  · intro i j
    split <;> norm_num
  · intro i j h t
    by_cases ij : Near N s (X i) (X j)
    · have h' := no_triangle N s (X i) (X j) (X t) hs wide ij
      by_cases jt : Near N s (X j) (X t)
      · simp [jt,h' jt]
      · simp [jt]
        split <;> norm_num
    · simp [ij] at h

/-- A bound for an arbitrary priced test of such a band. -/
theorem band (p u v : ℝ) (h : p ≤ 1/2) (hu : v ≤ u) :
    p*u+(1-p)*v ≤ (u+v)/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

/-- A single price for every cyclic difference distribution, irrespective of word size. -/
theorem contrast {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (X : ι → ℤ) (N s : ℤ) (hs : 0 ≤ s)
    (wide : 3*s < N) [DecidableRel (Near N s)] (z : ι → ι → ℝ)
    (u v : ℝ) (vu : v ≤ u)
    (inside : ∀ i j, |z i j| ≤ u)
    (outside : ∀ i j, ¬ Near N s (X i) (X j) → |z i j| ≤ v) :
    |∑ i, p i * ∑ j, p j * z i j| ≤ (u+v)/2 := by
  let e (i j : ι) : ℝ := if Near N s (X i) (X j) then 1 else 0
  have localprice (i : ι) :
      |∑ j, p j * z i j| ≤ v + (∑ j, p j * e i j)*(u-v) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, (p j*v + p j*e i j*(u-v)) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hp j)]
        by_cases h : Near N s (X i) (X j)
        · simp only [e,if_pos h,mul_one]
          nlinarith [mul_le_mul_of_nonneg_left (inside i j) (hp j)]
        · simpa only [e,if_neg h,mul_zero,zero_mul,add_zero] using
            mul_le_mul_of_nonneg_left (outside i j h) (hp j)
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, mass, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (p i*v + (p i * ∑ j, p j*e i j)*(u-v)) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hp i)]
      simpa only [mul_add,mul_assoc] using mul_le_mul_of_nonneg_left (localprice i) (hp i)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, mass, one_mul]
      have h : (∑ i, p i * ∑ j, p j*e i j) ≤ 1/2 := half p hp mass X N s hs wide
      nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr vu)]

/-- A dual bound per term implies a bound on the full mixed schedule.
The choices w=1 and w=sqrt(1+d) give the two price conventions. -/
theorem mixture {ι : Type*} [Fintype ι] (coeff a w : ι → ℝ) (M K : ℝ)
    (positive : 0 < K) (margin : M ≤ ∑ i, coeff i*a i)
    (test : ∀ i, |a i| ≤ K*w i) :
    M/K ≤ ∑ i, |coeff i| * w i := by
  apply (div_le_iff₀ positive).mpr
  rw [Finset.sum_mul]
  refine margin.trans (sum_le_sum ?_)
  intro i _
  calc
    _ ≤ |coeff i * a i| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, mul_assoc, mul_comm (w i)]
      exact mul_le_mul_of_nonneg_left (test i) (abs_nonneg _)

end PQSP.Wave
