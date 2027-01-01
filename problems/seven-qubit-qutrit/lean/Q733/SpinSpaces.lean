import Mathlib.Data.Real.Sqrt
import Q733.CutTests
import Q733.Exterior
import Mathlib.Tactic.FinCases

/-!
The two-probe calculation uses an ordinary bilinear dot product, even on
complex vectors. The central equivalence here includes dependent inputs.
The seven-qubit spin reduction and the eigenvalue inputs are separate.
-/
namespace Q733.SpinSpaces
noncomputable section
set_option maxHeartbeats 1800000

abbrev Vec := Fin 3 → ℂ
abbrev Block := Matrix (Fin 3) (Fin 3) ℂ

def dot (u v : Vec) : ℂ := u 0*v 0 + u 1*v 1 + u 2*v 2

def cr (u v : Vec) : Vec :=
  ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]

def delta (a b c d : Vec) : ℂ := dot a b * dot c d - dot a d * dot c b

/-- The kernel equations on the eight-dimensional space of traceless matrices. -/
def blind (a b c d : Vec) (M : Block) : Prop :=
  (M 0 0 + M 1 1 + M 2 2 = 0) ∧
  (∀ j, dot a (fun i => M i j) = 0 ∧ dot c (fun i => M i j) = 0) ∧
  (∀ i, dot b (M i) = 0 ∧ dot d (M i) = 0)

theorem cross_dot (a c : Vec) : dot a (cr a c) = 0 ∧ dot c (cr a c) = 0 := by
  constructor <;> simp [dot, cr] <;> ring

theorem pair_volume (a b c d : Vec) : dot (cr a c) (cr b d) = delta a b c d := by
  simp [dot, cr, delta]
  ring

theorem flat (a c : Vec) (h : cr a c = 0) (i j : Fin 3) :
    a i*c j = c i*a j := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [cr] at h0 h1 h2
  rw [mul_comm (c i)]
  fin_cases i <;> fin_cases j
  · rfl
  · exact sub_eq_zero.mp h2
  · exact (sub_eq_zero.mp h1).symm
  · exact (sub_eq_zero.mp h2).symm
  · rfl
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
  · exact (sub_eq_zero.mp h0).symm
  · rfl

theorem normal (a c x : Vec) (u : dot a x = 0) (v : dot c x = 0) :
    cr (cr a c) x = 0 := by
  funext i
  have h : cr (cr a c) x i = c i * dot a x - a i * dot c x := by
    fin_cases i <;> simp [cr, dot] <;> ring
  rw [h, u, v]
  simp

/-- No independence assumption is needed in this identity. -/
theorem trace_transfer (a b c d : Vec) (M : Block) (h : blind a b c d M)
    (i j : Fin 3) : delta a b c d * M i j = 0 := by
  let n := cr a c
  let m := cr b d
  have z (k : Fin 3) : n k * M i j = M k j * n i :=
    flat n (fun r => M r j) (normal a c _ (h.2.1 j).1 (h.2.1 j).2) k i
  have r (k : Fin 3) : m k * M k j = M k k * m j :=
    flat m (M k) (normal b d _ (h.2.2 k).1 (h.2.2 k).2) k j
  have e (k : Fin 3) : n k*m k*M i j = n i*m j*M k k := by
    linear_combination m k * z k + n i * r k
  rw [← pair_volume]
  change (n 0*m 0+n 1*m 1+n 2*m 2)*M i j = 0
  rw [add_mul, add_mul, e 0, e 1, e 2, ← mul_add, ← mul_add, h.1, mul_zero]

theorem one_normal (a : Vec) : ∃ x : Vec, x ≠ 0 ∧ dot a x = 0 := by
  by_cases h : a 0 = 0
  · refine ⟨![1,0,0], ?_, by simp [dot, h]⟩
    intro hh
    have := congrFun hh 0
    simp at this
  · refine ⟨![a 1,-a 0,0], ?_, ?_⟩
    · intro hh
      have := congrFun hh 1
      simp [h] at this
    · simp [dot]
      ring

theorem follow_normal (a c x : Vec) (ne : a ≠ 0) (h : cr a c = 0)
    (n : dot a x = 0) : dot c x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := Function.ne_iff.mp ne
  apply mul_left_cancel₀ hi
  have e : a i * dot c x = c i * dot a x := by
    unfold dot
    linear_combination x 0 * flat a c h i 0 + x 1 * flat a c h i 1 + x 2 * flat a c h i 2
  rw [e, n, mul_zero, mul_zero]

theorem two_normals (a c : Vec) :
    ∃ x : Vec, x ≠ 0 ∧ dot a x = 0 ∧ dot c x = 0 := by
  by_cases h : cr a c = 0
  · by_cases ha : a = 0
    · obtain ⟨x, hx, e⟩ := one_normal c
      exact ⟨x, hx, by simp [ha, dot], e⟩
    · obtain ⟨x, hx, e⟩ := one_normal a
      exact ⟨x, hx, e, follow_normal a c x ha h e⟩
  · exact ⟨cr a c, h, cross_dot a c⟩

theorem three_normals (a c y : Vec) (h : cr a c = 0) :
    ∃ x : Vec, x ≠ 0 ∧ dot a x = 0 ∧ dot c x = 0 ∧ dot y x = 0 := by
  by_cases ha : a = 0
  · obtain ⟨x, hx, e, f⟩ := two_normals c y
    exact ⟨x, hx, by simp [ha, dot], e, f⟩
  · obtain ⟨x, hx, e, f⟩ := two_normals a y
    exact ⟨x, hx, e, follow_normal a c x ha h e, f⟩

theorem outer_blind (a b c d x y : Vec) (hx : x ≠ 0) (hy : y ≠ 0)
    (p : dot a x = 0 ∧ dot c x = 0) (q : dot b y = 0 ∧ dot d y = 0)
    (e : dot x y = 0) : ∃ M : Block, M ≠ 0 ∧ blind a b c d M := by
  refine ⟨fun i j => x i*y j, ?_, e, ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
    exact fun h => mul_ne_zero hi hj (congrFun (congrFun h i) j)
  · intro j
    unfold dot at *
    constructor
    · linear_combination y j * p.1
    · linear_combination y j * p.2
  · intro i
    unfold dot at *
    constructor
    · linear_combination x i * q.1
    · linear_combination x i * q.2

/-- Exact rank-loss criterion, including both kinds of dependent columns. -/
theorem quartic_criterion (a b c d : Vec) :
    (∃ M : Block, M ≠ 0 ∧ blind a b c d M) ↔ delta a b c d = 0 := by
  constructor
  · rintro ⟨M, ne, h⟩
    by_contra H
    apply ne
    funext i j
    exact (mul_eq_zero.mp (trace_transfer a b c d M h i j)).resolve_left H
  · intro H
    by_cases h : cr a c = 0
    · obtain ⟨y, hy, q⟩ := two_normals b d
      obtain ⟨x, hx, e, f, g⟩ := three_normals a c y h
      have r : dot x y = 0 := by
        unfold dot at *
        linear_combination g
      exact outer_blind a b c d x y hx hy ⟨e, f⟩ q r
    by_cases k : cr b d = 0
    · obtain ⟨y, hy, e, f, g⟩ := three_normals b d (cr a c) k
      exact outer_blind a b c d (cr a c) y h hy (cross_dot a c) ⟨e,f⟩ g
    exact outer_blind a b c d (cr a c) (cr b d) h k (cross_dot a c)
      (cross_dot b d) ((pair_volume a b c d).trans H)

/-- A polynomial of degree at most two cannot miss all three retries. -/
theorem retry (a b c : ℂ) (h : a ≠ 0) :
    (a+b+c ≠ 0) ∨ (a+2*b+4*c ≠ 0) ∨ (a+3*b+9*c ≠ 0) := by
  by_contra! bad
  apply h
  linear_combination 3*bad.1 - 3*bad.2.1 + bad.2.2

/-- Contribution of a complementary pair of real squared singular values. -/
theorem paired_cubic (x : ℝ) :
    (3*x^2 - 2*x^3) + (3*(1-x)^2 - 2*(1-x)^3) = 1 := by ring

/-- Complementary eigenvalues give a fixed nonzero scalar in the contraction. -/
theorem recover_scalar (x y z : ℝ) :
    1 + (3*x^2 - 2*x^3 + (3*(1-x)^2 - 2*(1-x)^3) +
         (3*y^2 - 2*y^3 + (3*(1-y)^2 - 2*(1-y)^3)) +
         (3*z^2 - 2*z^3 + (3*(1-z)^2 - 2*(1-z)^3))) / 27 = 10/9 := by ring

/-- Norm and phase conventions for the parameter sphere. -/
theorem sphere (a b c d : ℝ) :
    (2*(a*c+b*d))^2+(2*(a*d-b*c))^2+(a^2+b^2-c^2-d^2)^2 =
      (a^2+b^2+c^2+d^2)^2 := by ring

/-- A change of chart taking one spin pair to another has no singular direction. -/
theorem chart (u v r s : ℝ) (h : 0 < u^2+v^2) (k : 0 < r^2+s^2) :
    0 < (u*r-v*s)^2+(v*r+u*s)^2 := by
  have e : (u*r-v*s)^2+(v*r+u*s)^2 = (u^2+v^2)*(r^2+s^2) := by ring
  rw [e]
  exact mul_pos h k

/-- The descending sequence used for the pencil. -/
def chain {X Y : Type} (T U : X → Y) : ℕ → Set X
  | 0 => Set.univ
  | n+1 => {x | x ∈ chain T U n ∧ ∃ y ∈ chain T U n, U x = T y}

theorem keep {X Y : Type} (T U : X → Y) (P : Set X)
    (h : ∀ x ∈ P, ∃ y ∈ P, U x = T y) (n : ℕ) :
    P ⊆ chain T U n := by
  induction n with
  | zero => exact Set.subset_univ P
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, e⟩ := h x hx
    exact ⟨ih hx, y, ih hy, e⟩

theorem stationary {X Y : Type} (T U : X → Y) (n : ℕ)
    (h : chain T U n = chain T U (n+1)) :
    ∀ x ∈ chain T U n, ∃ y ∈ chain T U n, U x = T y := by
  intro x hx
  have ht : x ∈ chain T U (n+1) := h ▸ hx
  exact ht.2

/-- With s the lower spectral sum and c the overlap coefficient, verify a trial d. -/
theorem spectral (s c D β d : ℝ) (hD : 0 ≤ D)
    (hb : 0 ≤ β) (hc : 0 ≤ c) (test : s-c*β^2 ≤ 2*D^2)
    (be : β ≤ 1) (over : β ≤ 1/2 + D/Real.sqrt 3)
    (good : 2*d^2 ≤ s-c*min 1 ((1/2+d/Real.sqrt 3)^2)) : d ≤ D := by
  apply le_of_not_gt
  intro bad
  have h : β ≤ 1/2 + d/Real.sqrt 3 := by
    have w := div_le_div_of_nonneg_right bad.le (Real.sqrt_nonneg 3)
    linarith only [over, w]
  have bm : β^2 ≤ min 1 ((1/2+d/Real.sqrt 3)^2) := by
    apply le_min
    · linarith only [mul_nonneg (sub_nonneg.mpr be) (add_nonneg zero_le_one hb)]
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb (hb.trans h))]
  have plus : 0 < d+D := by linarith only [hD, bad]
  have e : D^2 < d^2 := by
    linarith only [mul_pos (sub_pos.mpr bad) plus]
  linarith only [e, test, good, mul_le_mul_of_nonneg_left bm hc]

/-- Transfer of a lower defect bound to a lower bound on an escape amplitude. -/
theorem escape (d D x y : ℝ) (h : 0 ≤ x) (g : 0 ≤ y) (cap : x ≤ 1)
    (price : 10*x+6*x^2 ≤ d) (floor : d ≤ D)
    (cost : y < 1 → D ≤ 10*y+6*y^2) : x^2/3 ≤ y^2/3 := by
  by_cases t : x ≤ y
  · nlinarith only [mul_nonneg (sub_nonneg.mpr t) (add_nonneg h g)]
  · have p : y < x := lt_of_not_ge t
    have v := cost (lt_of_lt_of_le p cap)
    nlinarith only [p, v, price, floor, mul_nonneg (sub_nonneg.mpr p.le) (add_nonneg h g)]

/-- The rational lower bound in the worked six-space, using the spectral inputs. -/
theorem spectral_example (D β : ℝ) (hD : 0 ≤ D) (hb : 0 ≤ β)
    (test : 16-16*β^2 ≤ 2*D^2) (be : β ≤ 1) (over : β ≤ 1/2 + D/Real.sqrt 3) :
    199/250 ≤ D := by
  apply spectral 16 16 D β (199/250) hD hb (by norm_num) test be over
  have s : (173205:ℝ)/100000 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have b : (1:ℝ)/2+(199/250)/Real.sqrt 3 ≤ 1/2+(199/250)/(173205/100000) := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 199/250)
      (by norm_num : (0:ℝ) < 173205/100000) s
    linarith only [h]
  have e := pow_le_pow_left₀ (by positivity) b 2
  have m := (min_le_right (1:ℝ) _).trans e
  linarith only [m]

/-- Miss probability for the same example, given the projection estimate. -/
theorem escape_example (D y : ℝ) (g : 0 ≤ y) (floor : 199/250 ≤ D)
    (cost : y < 1 → D ≤ 10*y+6*y^2) :
    (1903/25000:ℝ)^2/3 ≤ y^2/3 :=
  escape (199/250) D (1903/25000) y (by norm_num) g (by norm_num)
    (by norm_num) floor cost

end
end Q733.SpinSpaces
