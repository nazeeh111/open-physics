import PQSP.Mismatch
import PQSP.SumFree
import PQSP.Contacts

/-! A moving interval for the endpoint correction, a path certificate,
and the finite inequalities for the mixed Gaussian comparison.
The analytic estimates and limits are proved separately in the paper. -/
noncomputable section
namespace PQSP.Mesh
open Finset

/-- The interval may shrink by u on either side during this step. -/
theorem move (a b x u J : ℝ) (left : a ≤ x) (right : x ≤ b)
    (h : u ≤ J) (wide : 2*(J+u) ≤ b-a) :
    ∃ y, (y = x+J ∨ y = x-J) ∧ a+u ≤ y ∧ y ≤ b-u := by
  rcases le_total (2*x) (a+b) with near|near
  · exact ⟨x+J, Or.inl rfl, by linarith, by linarith⟩
  · exact ⟨x-J, Or.inr rfl, by linarith, by linarith⟩

/-- All moving intervals have a simultaneously feasible signed path.
The speed and width conditions are required only through the given horizon. -/
theorem path (a b u J : ℕ → ℝ) (n : ℕ)
    (init : a 0 ≤ 0 ∧ 0 ≤ b 0)
    (speed : ∀ i < n, u i ≤ J i)
    (wide : ∀ i < n, 2*(J i+u i) ≤ b i-a i)
    (next : ∀ i < n, a (i+1) ≤ a i+u i ∧ b i-u i ≤ b (i+1)) :
    ∃ x : ℕ → ℝ, x 0 = 0 ∧ (∀ i ≤ n, a i ≤ x i ∧ x i ≤ b i) ∧
      ∀ i < n, x (i+1) = x i+J i ∨ x (i+1) = x i-J i := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, rfl, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      exact init
    · intro i hi
      omega
  | succ n ih =>
    obtain ⟨x, hz, hx, hs⟩ := ih (fun i hi => speed i (by omega))
      (fun i hi => wide i (by omega)) (fun i hi => next i (by omega))
    obtain ⟨y, step, lo, hi⟩ := move (a n) (b n) (x n) (u n) (J n)
      (hx n le_rfl).1 (hx n le_rfl).2 (speed n (by omega)) (wide n (by omega))
    have h := next n (by omega)
    refine ⟨fun i => if i = n+1 then y else x i, by simp [hz], ?_, ?_⟩
    · intro i hn
      by_cases e : i = n+1
      · subst i
        simp only [if_true]
        exact ⟨h.1.trans lo, hi.trans h.2⟩
      · simp only [if_neg e]
        exact hx i (by omega)
    · intro i hi'
      by_cases e : i = n
      · subst i
        simpa using step
      · have h' : i+1 ≠ n+1 := by omega
        have ne : i ≠ n+1 := by omega
        simp only [if_neg h', if_neg ne]
        exact hs i (by omega)

/-- Two comparisons yield the width used in the motion argument. -/
theorem width (p t vi vj W pi pj di dj : ℝ)
    (si : t ≤ di) (sj : t ≤ dj)
    (pair : vi-vj ≤ 2*W+pi+pj-2*min di dj) :
    2*t-2*p ≤ (-p+(vj+W+pj)) - (p+(vi-W-pi)) := by
  have h := le_min si sj
  linarith

/-- Breadth-first distances in an optimistic graph also bound every path
of real admissible edges. The hypothesis is the local rank certificate. -/
theorem cut {V : Type*} (edge : V → V → Prop) (rank : V → ℕ)
    (certificate : ∀ u v, edge u v → rank v ≤ rank u + 1)
    (x : ℕ → V) (n : ℕ) (steps : ∀ j < n, edge (x j) (x (j+1))) :
    rank (x n) ≤ rank (x 0) + n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := ih fun j hj => steps j (by omega)
    have e := certificate _ _ (steps n (by omega))
    omega

/-- If a sequence crosses an empty subinterval, one step crosses it. -/
theorem crossing (x : ℕ → ℝ) (n : ℕ) (a b : ℝ) (ab : a < b)
    (left : x 0 ≤ a) (right : b ≤ x n)
    (hole : ∀ i ≤ n, x i ≤ a ∨ b ≤ x i) :
    ∃ j < n, b-a ≤ |x (j+1)-x j| := by
  induction n with
  | zero => linarith
  | succ n ih =>
    rcases hole n (by omega) with h|h
    · exact ⟨n, by omega, le_trans (sub_le_sub right h) (le_abs_self _)⟩
    · obtain ⟨j, hj, ht⟩ := ih h (fun i hi => hole i (by omega))
      exact ⟨j, by omega, ht⟩

/-- The coefficient of C_j can always be expressed as four priced terms
and a constant, by reflection. A and B denote W_b and W_{j-b}. -/
theorem fold (A B C U : ℝ)
    (addition : U+C = 2*(2*A-1)*(2*B-1)) :
    U = 8*A*B-4*A-4*B-C+2 := by
  linarith

/-- At y and its reflected point the signs in the cosine expansion
control the omitted odd frequencies. -/
theorem odd_bound (U total omitted band mass : ℝ)
    (reflected : 0 ≤ U - 2*total)
    (decomp : total = omitted + band)
    (tail : -(1/2-mass) ≤ omitted) :
    -(1-2*mass) ≤ U - 2*band := by
  linarith

/-- Both sides of the mixed-price functional on a word. Inputs are
the bands' masses and the cosine sums at the test point. -/
theorem word_dual (y U E O cE cO : ℝ)
    (lo : 0 ≤ y) (hi : y ≤ 1) (e : E ≤ 1/2) (o : O ≤ 1/2)
    (bE : cE ≤ E) (bO : -O ≤ cO) (e0 : 0 ≤ E) (o0 : 0 ≤ O)
    (outside : U-cE ≤ 1-E) (reflected : -(1-2*O) ≤ U-2*cO) :
    |y*U + (2-y)*E - y*cE - 2*O - 2*y*cO| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left reflected lo, mul_le_mul_of_nonneg_left bE lo,
      mul_le_mul_of_nonneg_right hi e0,
      mul_nonneg (show 0 ≤ 1-y by linarith) (show 0 ≤ 1-2*O by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left outside lo,
      mul_nonneg (show 0 ≤ 1-y by linarith) (show 0 ≤ 1-2*E by linarith),
      mul_le_mul_of_nonneg_left bO lo,mul_le_mul_of_nonneg_right hi o0]

/-- The fixed cosine-fold sign estimate at a lower singleton. -/
theorem singleton (a c u v : ℝ) (ge : 0 ≤ c) (h : c ≤ a)
    (left : u ≤ c/4) (right : v ≤ c/4) : 0 ≤ 2*(a-2*u-v) := by
  linarith

/-- In the rational split each allowed integer move now has unit size.
This is why the cost of the exchange is divided by two. -/
theorem unit {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, B x y = B y x)
    (x u v : V) (h : B x x ≤ B (x + (u - v)) (x + (u - v))) :
    B x v - B x u ≤ B (u-v) (u-v) / 2 := by
  have step := PQSP.Contacts.expand B symm x (u-v) 1
  rw [one_smul, map_sub (B x)] at step
  linarith

/-- Both child lists contain a member of every primary group. -/
theorem preserve (n m : ℕ) (p L : ℝ) (large : L < p*n)
    (other : L < (1-p)*n) (close : |(m:ℝ) - p*n| ≤ L) :
    0 < m ∧ m < n := by
  have bounds := abs_le.mp close
  have lo : (0:ℝ) < m := by linarith
  have hi : (m:ℝ) < n := by linarith
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

/-- One integer unit either way is feasible on each tuple. -/
theorem tuple (r a : ℤ) (ha : 1 ≤ a) (hr : a < r) (t : ℤ) (ht : |t| ≤ 1) :
    0 ≤ a+t ∧ a+t ≤ r ∧ ((a+t:ℤ):ℝ) - a = t := by
  rw [abs_le] at ht
  refine ⟨by omega,by omega,?_⟩
  push_cast
  ring

/-- Subtracting the represented high-root density makes the low count exact. -/
theorem counts (m u l : ℕ) (p integral base primary : ℝ)
    (mass : integral = -((m:ℝ) - u - p*l))
    (zero : base + primary = 0) :
    (u:ℝ) + (base + (primary-integral) + p*l) = m := by
  linarith

/-- Passage from the centered field to the two maxima. This form does
not assume either maximum occurs at a particular point. -/
theorem centered {X : Type*} (A B f S : X → ℝ) (p L M : ℝ)
    (bounds : ∀ x, A x ≤ p*L + S x ∧ B x ≤ (1-p)*L - S x)
    (osc : ∀ x y, S x - S y ≤ M) (sum : ∀ x, f x = A x + B x) :
    ∀ x y, A x + B y ≤ L + M ∧ f x ≤ L := by
  intro x y
  constructor
  · linarith [(bounds x).1, (bounds y).2, osc x y]
  · linarith [(bounds x).1, (bounds x).2, sum x]

end PQSP.Mesh
