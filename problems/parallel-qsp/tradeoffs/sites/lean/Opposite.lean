import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# The periodic lower test at the critical scale

The unit circle distance is built from the two integers bracketing a
real argument. The last theorem gives the lower bound for any two
ordered lists when their test phases differ by half a period, including
all integer corrections to individual differences.
-/

open Finset
namespace ManySites.Transfer
noncomputable section
variable {k : ℕ}

/-- Distance to the integer lattice. -/
def saw (x : ℝ) : ℝ :=
  min (x - (⌊x⌋ : ℝ)) ((⌊x⌋ : ℝ)+1-x)

theorem saw_le (x : ℝ) (z : ℤ) : saw x ≤ |x-z| := by
  rcases le_or_gt z ⌊x⌋ with h|h
  · have h' : (z : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr h
    exact (min_le_left _ _).trans ((sub_le_sub_left h' x).trans (le_abs_self _))
  · have h' : (⌊x⌋ : ℝ)+1 ≤ z := by
      exact_mod_cast (Int.add_one_le_iff.mpr h)
    apply (min_le_right _ _).trans
    linarith only [h',neg_le_abs (x-(z:ℝ))]

theorem saw_attained (x : ℝ) : ∃ z : ℤ, saw x = |x-z| := by
  unfold saw
  rcases le_total (x - (⌊x⌋ : ℝ)) ((⌊x⌋ : ℝ)+1-x) with h|h
  · exact ⟨⌊x⌋, (min_eq_left h).trans (abs_of_nonneg
      (sub_nonneg.mpr (Int.floor_le x))).symm⟩
  · refine ⟨⌊x⌋+1, ?_⟩
    rw [min_eq_right h,Int.cast_add, Int.cast_one,
      abs_of_nonpos (sub_nonpos.mpr (Int.lt_floor_add_one x).le)]
    ring

theorem saw_lipschitz (x y : ℝ) : saw x - saw y ≤ |x-y| := by
  obtain ⟨z,hz⟩ := saw_attained y
  have h : |x-z| ≤ |x-y|+|y-z| := by
    convert abs_add_le (x-y) (y-(z:ℝ)) using 2
    ring
  linarith only [saw_le x z,hz,h]

theorem saw_translate (x : ℝ) (n : ℤ) : saw (x+n) = saw x := by
  have h : ⌊x+n⌋ = ⌊x⌋+n := by
    rw [Int.floor_eq_iff,Int.cast_add]
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
  unfold saw
  rw [h,Int.cast_add]
  congr 1 <;> ring

theorem saw_center (x : ℝ) (hx : -1/2 ≤ x ∧ x ≤ 1/2) : saw x = |x| := by
  rcases le_total 0 x with h|h
  · have a : ⌊x⌋ = 0 := by
      rw [Int.floor_eq_iff,Int.cast_zero]
      exact ⟨h,by linarith⟩
    unfold saw
    rw [a,Int.cast_zero,sub_zero,abs_of_nonneg h]
    exact min_eq_left (by linarith)
  · by_cases h' : x = 0
    · subst x
      norm_num [saw]
    have hh : x < 0 := lt_of_le_of_ne h h'
    have a : ⌊x⌋ = -1 := by
      rw [Int.floor_eq_iff,Int.cast_neg,Int.cast_one]
      constructor <;> linarith
    unfold saw
    rw [a, Int.cast_neg,Int.cast_one,abs_of_nonpos h,min_eq_right (by linarith)]
    ring

theorem saw_middle (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) :
    saw (a-1/2) = 1/2 - min a (1-a) := by
  have hc : -1/2 ≤ a-1/2 ∧ a-1/2 ≤ 1/2 := by
    constructor <;> linarith only [ha.1, ha.2]
  rw [saw_center (a-1/2) hc]
  rcases le_total a (1-a) with h|h
  · have hn : a-1/2 ≤ 0 := by linarith only [h]
    rw [min_eq_left h,abs_of_nonpos hn]
    ring
  · have hp : 0 ≤ a-1/2 := by linarith only [h]
    rw [min_eq_right h,abs_of_nonneg hp]
    ring

theorem saw_half (x : ℝ) : saw (x+1/2) = 1/2 - saw x := by
  let a : ℝ := x - (⌊x⌋ : ℝ)
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    dsimp only [a]
    constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]
  have hn : saw (x+1/2) = saw (a-1/2) := by
    rw [← saw_translate (a-1/2) (⌊x⌋+1),Int.cast_add,Int.cast_one]
    congr 1
    dsimp only [a]
    ring
  have hu : saw x = min a (1-a) := by
    dsimp only [saw,a]
    congr 1
    ring
  rw [hn,hu]
  exact saw_middle a ha

/-- The periodic distance to the height C modulo 4/7. -/
def testHeight (C x : ℝ) : ℝ := (4/7) * saw ((x-C)*(7/4))

theorem height_lipschitz (C x y : ℝ) :
    testHeight C x - testHeight C y ≤ |x-y| := by
  have h := saw_lipschitz ((x-C)*(7/4)) ((y-C)*(7/4))
  rw [show (x-C)*(7/4)-(y-C)*(7/4)=(x-y)*(7/4) by ring,
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 7/4)] at h
  unfold testHeight
  linarith only [h]

theorem height_near (C x : ℝ) (m : ℤ)
    (hd : |x - (C + (4/7)*m)| ≤ 2/7) :
    testHeight C x = |x - (C + (4/7)*m)| := by
  let t : ℝ := (x - (C + (4/7)*m))*(7/4)
  have h : -1/2 ≤ t ∧ t ≤ 1/2 := by
    dsimp only [t]
    constructor <;> linarith [abs_le.mp hd]
  have he : (x-C)*(7/4) = t + m := by dsimp only [t]; ring
  unfold testHeight
  rw [he,saw_translate,saw_center _ h]
  dsimp only [t]
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 7/4)]
  ring

theorem height_opposite (A B R x : ℝ) (m : ℤ)
    (hR : R = B - A + 2/7 + (4/7)*m) :
    testHeight B (R+x) = 2/7 - testHeight A x := by
  have he : (R+x-B)*(7/4) = (x-A)*(7/4) + 1/2 + m := by rw [hR]; ring
  unfold testHeight
  rw [he,saw_translate,saw_half]
  ring

#print axioms saw_le
#print axioms saw_attained
#print axioms saw_lipschitz
#print axioms saw_translate
#print axioms saw_center
#print axioms saw_middle
#print axioms saw_half
#print axioms height_lipschitz
#print axioms height_near
#print axioms height_opposite

/-- Evaluate the nearest representative of the periodic distance on the ramp. -/
theorem ramp_height (K C x : ℝ) (hp : 0 < K)
    (hc : 4/7 ≤ C ∧ C ≤ 6/7) (hx : 0 ≤ x ∧ x ≤ C/2) :
    K * (x - testHeight C x) =
      K*x - |K*x - (K*C - 4*K/7)| := by
  have hd : |x-(C+(4/7)*((-1:ℤ):ℝ))| ≤ 2/7 := by
    rw [Int.cast_neg, Int.cast_one,abs_le]
    constructor <;> linarith
  have he : K*x - (K*C - 4*K/7) = K*(x-(C+(4/7)*((-1:ℤ):ℝ))) := by
    rw [Int.cast_neg, Int.cast_one]
    ring
  rw [height_near C x (-1) hd, he, abs_mul,abs_of_pos hp,mul_sub]

/-- The ramp up to rank a, followed by a plateau at a/k. -/
def ramp (k a i : ℕ) : ℝ :=
  if i < a then (i:ℝ)/2/k else (a:ℝ)/k

theorem ramp_value (k a l i : ℕ) (hk : 0 < k) (hl : l ≤ a)
    (ha : 4*(k:ℝ) ≤ 7*a ∧ 7*(a:ℝ) ≤ 6*k)
    (hcut : (l:ℝ)-1 ≤ 2*((a:ℝ)-4*k/7) ∧ 2*((a:ℝ)-4*k/7) ≤ l) :
    (k:ℝ) * (ramp k a i - testHeight ((a:ℝ)/k) (ramp k a i)) =
      a + (if i<a then -4*(k:ℝ)/7 else 0) +
        (if i<l then (i:ℝ)-2*((a:ℝ)-4*k/7) else 0) := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hc : 4/7 ≤ (a:ℝ)/k ∧ (a:ℝ)/k ≤ 6/7 := by
    rw [le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith
  by_cases hi : i < a
  · have hia : (i:ℝ) ≤ a := Nat.cast_le.mpr hi.le
    have hx : 0 ≤ (i:ℝ)/2/k ∧ (i:ℝ)/2/k ≤ (a:ℝ)/k/2 := by
      constructor
      · positivity
      · rw [div_right_comm]
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hia hp.le)
          (by norm_num)
    rw [ramp,if_pos hi,if_pos hi,ramp_height _ _ _ hp hc hx,
        mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
    by_cases hj : i < l
    · have hj' : (i:ℝ)+1 ≤ l := by exact_mod_cast (Nat.succ_le_of_lt hj)
      have hn : (i:ℝ)/2-((a:ℝ)-4*k/7) ≤ 0 := by linarith
      rw [if_pos hj,abs_of_nonpos hn]
      ring
    · have hj' : (l:ℝ) ≤ i := Nat.cast_le.mpr (le_of_not_gt hj)
      have hn : 0 ≤ (i:ℝ)/2-((a:ℝ)-4*k/7) := by linarith
      rw [if_neg hj,abs_of_nonneg hn]
      ring
  · have hj : ¬i<l := fun h => hi (lt_of_lt_of_le h hl)
    have h0 : testHeight ((a:ℝ)/k) ((a:ℝ)/k) = 0 := by
      have h := height_near ((a:ℝ)/k) ((a:ℝ)/k) 0
      norm_num at h
      exact h
    simp [ramp, hi,hj,h0, mul_div_cancel₀ _ hp.ne']

/-- Sum the elementary affine branch before the turn. -/
theorem affine_sum (m : ℕ) (y : ℝ) :
    (∑ i ∈ range m, ((i:ℝ)-y)) = (m:ℝ)*((m:ℝ)-1)/2 - m*y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem initial_segment (a k : ℕ) (h : a ≤ k) :
    ((range k).filter (fun i => i<a)) = range a := by
  ext i
  simp only [mem_filter,mem_range]
  exact ⟨fun H => H.2,fun H => ⟨lt_of_lt_of_le H h,H⟩⟩

/-- The full scaled sum with its exact fractional-part correction. -/
theorem ramp_sum (k a l : ℕ) (hk : 0 < k) (hak : a ≤ k) (hl : l ≤ a)
    (ha : 4*(k:ℝ) ≤ 7*a ∧ 7*(a:ℝ) ≤ 6*k)
    (hcut : (l:ℝ)-1 ≤ 2*((a:ℝ)-4*k/7) ∧ 2*((a:ℝ)-4*k/7) ≤ l) :
    let ρ : ℝ := (l:ℝ)-2*((a:ℝ)-4*k/7)
    (k:ℝ) * (∑ i : Fin k, (ramp k a i - testHeight ((a:ℝ)/k) (ramp k a i))) =
      15*(k:ℝ)^2/56 - 2*((a:ℝ)-19*k/28)^2 - ((a:ℝ)-4*k/7) - ρ*(1-ρ)/2 := by
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun i => ramp k a i -
    testHeight ((a:ℝ)/k) (ramp k a i)), mul_sum]
  simp_rw [fun i => ramp_value k a l i hk hl ha hcut]
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← sum_filter,initial_segment a k hak,sum_const,card_range,nsmul_eq_mul,
    ← sum_filter,initial_segment l k (hl.trans hak),affine_sum]
  ring

#print axioms ramp_height
#print axioms ramp_value
#print axioms affine_sum
#print axioms initial_segment
#print axioms ramp_sum

/-- The two distance tests in the order in which the slots use them. -/
theorem tests_on_slots {k : ℕ} (R U V : Fin k → ℝ) (A B : ℝ)
    (hR : ∑ i,R i = 0)
    (hr : ∀ i, ∃ m : ℤ, R i = B-A+2/7+(4/7)*m) :
    (k:ℝ)*(2/7) + (∑ i,(U i - testHeight A (U i))) +
        (∑ i,(V i - testHeight B (V i))) ≤
      2 * ∑ i,max (R i+U i) (V i) := by
  have line (i : Fin k) :
      2/7 + (U i - testHeight A (U i)) + (V i - testHeight B (V i)) + R i ≤
        2 * max (R i + U i) (V i) := by
    obtain ⟨m,hm⟩ := hr i
    have h := height_lipschitz B (R i+U i) (V i)
    rw [height_opposite A B (R i) (U i) m hm] at h
    rcases le_total (V i) (R i+U i) with hle|hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      rw [max_eq_left hle]
      linarith only [h]
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      rw [max_eq_right hle]
      linarith only [h]
  have h := sum_le_sum (s:=univ) fun i _ => line i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,hR,add_zero,← mul_sum] at h
  exact h

/-- The real numerator of the lower correction for prescribed residues. -/
def loss (w e p : ℝ) : ℝ := 2*w^2 + w + 2*e^2 + p*(1-p)/2

/-- At opposite phases, the two permuted lists give a quadratic lower
bound with a known discrete correction. -/
theorem shifted_lists (k a b l t : ℕ) (hk : 0 < k)
    (hak : a ≤ k) (hbk : b ≤ k) (hl : l ≤ a) (ht : t ≤ b)
    (ha : 4*(k:ℝ) ≤ 7*a ∧ 7*(a:ℝ) ≤ 6*k)
    (hb : 4*(k:ℝ) ≤ 7*b ∧ 7*(b:ℝ) ≤ 6*k)
    (p e w : ℝ) (hp : 0 ≤ p ∧ p ≤ 1)
    (hpa : (l:ℝ)-2*((a:ℝ)-4*k/7) = p)
    (hpb : (t:ℝ)-2*((b:ℝ)-4*k/7) = p)
    (hea : (a:ℝ)-19*k/28 = w+e)
    (heb : (b:ℝ)-19*k/28 = w-e)
    (R : Fin k → ℝ) (π τ : Equiv.Perm (Fin k)) (hR : ∑ i,R i = 0)
    (hr : ∀ i, ∃ m : ℤ, R i = (b:ℝ)/k-(a:ℝ)/k+2/7+(4/7)*m) :
    23*(k:ℝ)^2/56 - 3*(k:ℝ)/28 - loss w e p ≤
      (k:ℝ) * ∑ i,max (R i+ramp k a (π i)) (ramp k b (τ i)) := by
  have h := tests_on_slots R (fun i => ramp k a (π i)) (fun i => ramp k b (τ i))
    ((a:ℝ)/k) ((b:ℝ)/k) hR hr
  dsimp only at h
  have eq1 := Equiv.sum_comp (π : Fin k ≃ Fin k) (fun i : Fin k => ramp k a i-testHeight ((a:ℝ)/k) (ramp k a i))
  have eq2 := Equiv.sum_comp (τ : Fin k ≃ Fin k) (fun i : Fin k => ramp k b i-testHeight ((b:ℝ)/k) (ramp k b i))
  rw [eq1,eq2] at h
  have H := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k)
  have ua := ramp_sum k a l hk hak hl ha (by constructor <;> linarith only [hp,hpa])
  have ub := ramp_sum k b t hk hbk ht hb (by constructor <;> linarith only [hp,hpb])
  simp only [hpa,hea] at ua
  simp only [hpb,heb] at ub
  unfold loss
  linarith only [H,ua,ub,hea,heb]

#print axioms tests_on_slots
#print axioms shifted_lists

/-- Bounded rounding residues, including the two extreme odd cases. -/
theorem residues (k : ℕ) :
    let j := (19*k+7)/28
    (28*j+7 ≤ 19*k+14 ∧ 19*k ≤ 28*j+7+14) ∧
    (k%2 = 0 ∨ k%7 = 0 ∨ (28*j+7 ≤ 19*k+12 ∧ 19*k ≤ 28*j+7+12)) := by
  dsimp only
  omega

theorem correction_bound (k : ℕ) :
    let w := (((19*k+7)/28:ℕ):ℝ)-19*(k:ℝ)/28
    let p := ((k%7:ℕ):ℝ)/7
    let e := ((k%2:ℕ):ℝ)
    loss w e p - 23*e/56 ≤ 2 := by
  let j := (19*k+7)/28
  let w := (j:ℝ)-19*(k:ℝ)/28
  let p := ((k%7:ℕ):ℝ)/7
  let e := ((k%2:ℕ):ℝ)
  change loss w e p - 23*e/56 ≤ 2
  have eq : loss w e p - 23*e/56 =
      2*(w+1/4)^2 - (p-1/2)^2/2 + 2*e^2 - 23*e/56 := by
    unfold loss
    ring
  rw [eq]
  obtain ⟨⟨hi,lo⟩,disj⟩ := residues k
  have h₁ : 28*(j:ℝ)+7 ≤ 19*(k:ℝ)+14 := by exact_mod_cast hi
  have h₂ : 19*(k:ℝ) ≤ 28*(j:ℝ)+7+14 := by exact_mod_cast lo
  have hw : (w+1/4)^2 ≤ 1/4 := by
    dsimp only [w]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rcases disj with he|hp|⟨hi',lo'⟩
  · have he' : e = 0 := by simp [e,he]
    rw [he']
    linarith [sq_nonneg (p-1/2)]
  · have hp' : p = 0 := by simp [p,hp]
    rw [hp']
    have he : e=0 ∨ e=1 := by
      rcases (show k%2=0 ∨ k%2=1 by omega) with h|h <;> simp [e,h]
    rcases he with h|h <;> rw [h] <;> linarith
  · have h₃ : 28*(j:ℝ)+7 ≤ 19*(k:ℝ)+12 := by exact_mod_cast hi'
    have h₄ : 19*(k:ℝ) ≤ 28*(j:ℝ)+7+12 := by exact_mod_cast lo'
    have hw' : (w+1/4)^2 ≤ 9/49 := by
      dsimp only [w]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)]
    have he : e=0 ∨ e=1 := by
      rcases (show k%2=0 ∨ k%2=1 by omega) with h|h <;> simp [e,h]
    rcases he with h|h <;> rw [h] <;> linarith only [hw',sq_nonneg (p-1/2)]

#print axioms residues
#print axioms correction_bound

/-- The two ramp lengths and the residue controlling the initial difference. -/
def middle (k : ℕ) := (19*k+7)/28
def firstHeight (k : ℕ) := middle k + k%2
def lastHeight (k : ℕ) := middle k - k%2
def moveResidue (k : ℕ) := (k-7*(k%2))/2
def turningPoint (k a : ℕ) := 2*a - 8*k/7

theorem shape_data (k a : ℕ)
    (ha : 4*k ≤ 7*a ∧ 7*a ≤ 6*k) :
    a ≤ k ∧ turningPoint k a ≤ a ∧
    (4*(k:ℝ) ≤ 7*a ∧ 7*(a:ℝ) ≤ 6*k) ∧
    (turningPoint k a:ℝ)-2*((a:ℝ)-4*k/7) = ((k%7:ℕ):ℝ)/7 := by
  have hc : 7*turningPoint k a + 8*k = 14*a + k%7 := by
    unfold turningPoint
    omega
  have hd : 7*(turningPoint k a:ℝ) + 8*k = 14*a + ((k%7:ℕ):ℝ) := by
    exact_mod_cast hc
  refine ⟨by omega,?_,?_,?_⟩
  · unfold turningPoint
    omega
  · exact_mod_cast ha
  · linarith only [hd]

theorem shapes (k : ℕ) (hk : 19 ≤ k) :
    (4*k ≤ 7*firstHeight k ∧ 7*firstHeight k ≤ 6*k) ∧
    (4*k ≤ 7*lastHeight k ∧ 7*lastHeight k ≤ 6*k) ∧
    moveResidue k ≤ k := by
  unfold firstHeight lastHeight middle moveResidue
  omega

theorem phase_data (k : ℕ) (hk : 19 ≤ k) :
    let w := (middle k:ℝ)-19*(k:ℝ)/28
    let e := ((k%2:ℕ):ℝ)
    (firstHeight k:ℝ)-19*k/28 = w+e ∧
    (lastHeight k:ℝ)-19*k/28 = w-e ∧
    (4/7:ℝ)*((moveResidue k:ℝ)/k) =
      (lastHeight k:ℝ)/k-(firstHeight k:ℝ)/k+2/7 := by
  have hm : 2*moveResidue k + 7*(k%2) = k := by unfold moveResidue; omega
  have hm' : 2*(moveResidue k:ℝ) + 7*((k%2:ℕ):ℝ) = k := by exact_mod_cast hm
  have hl : lastHeight k + k%2 = middle k := by
    unfold lastHeight middle
    omega
  have hl' : (lastHeight k:ℝ)+((k%2:ℕ):ℝ) = middle k := by exact_mod_cast hl
  have hf : (firstHeight k:ℝ) = (middle k:ℝ)+((k%2:ℕ):ℝ) := by
    unfold firstHeight
    rw [Nat.cast_add]
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  dsimp only
  refine ⟨by linarith only [hf],by linarith only [hl'],?_⟩
  apply mul_left_cancel₀ hp.ne'
  rw [mul_left_comm (k:ℝ) (4/7:ℝ),mul_add, mul_sub,mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  linarith only [hm',hl',hf]

/-- Move arbitrarily many integer copies at both ends. -/
def moved (k : ℕ) (ξ u : Fin k → ℤ) (i : Fin k) : ℝ :=
  (4/7)*((moveResidue k:ℝ)/k-(if (i:ℕ)<moveResidue k then 1 else 0)-ξ i+u i)

theorem moved_sum (k : ℕ) (hk : 19 ≤ k) (ξ u : Fin k → ℤ)
    (hξ : ∑ i,ξ i = 0) (hu : ∑ i,u i = 0) :
    ∑ i, moved k ξ u i = 0 := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hi : (∑ i : Fin k, if (i:ℕ)<moveResidue k then (1:ℝ) else 0) = moveResidue k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i<moveResidue k then (1:ℝ) else 0),
      ← sum_filter,initial_segment _ _ (shapes k hk).2.2,
      sum_const,card_range,nsmul_eq_mul,mul_one]
  unfold moved
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hp.ne',hi,← Int.cast_sum,hξ,← Int.cast_sum,hu]
  simp

theorem moved_residue (k : ℕ) (hk : 19 ≤ k) (ξ u : Fin k → ℤ) (i : Fin k) :
    ∃ m : ℤ, moved k ξ u i =
       (lastHeight k:ℝ)/k-(firstHeight k:ℝ)/k + 2/7 + (4/7)*m := by
  have hf := (phase_data k hk).2.2
  by_cases hi : (i:ℕ)<moveResidue k
  · refine ⟨-1-ξ i+u i, ?_⟩
    unfold moved
    rw [if_pos hi,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one]
    linarith only [hf]
  · refine ⟨-ξ i+u i,?_⟩
    unfold moved
    rw [if_neg hi,Int.cast_add,Int.cast_neg]
    linarith only [hf]

theorem width_parity (k : ℕ) :
    (k:ℝ)^2 = 4*((k*k/4:ℕ):ℝ)+((k%2:ℕ):ℝ) := by
  have h : k*k%4 = k%2 := by
    rw [Nat.mul_mod]
    rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with h|h|h|h <;>
      rw [h] <;> omega
  have h' : k*k = 4*(k*k/4) + k%2 := by
    have h₀ := Nat.mod_add_div (k*k) 4
    omega
  rw [pow_two]
  exact_mod_cast h'

#print axioms shape_data
#print axioms shapes
#print axioms phase_data
#print axioms moved_sum
#print axioms moved_residue
#print axioms width_parity

/-- On this range the ramp is exactly the pure profile in the manuscript. -/
theorem ramp_is_profile (k a : ℕ) (hk : 0 < k) (ha : 4*k ≤ 7*a ∧ 7*a ≤ 6*k)
    (i : Fin k) :
    ramp k a i =
      max (((i:ℕ):ℝ)/2/(k:ℝ))
        ((a:ℝ)/k-(if (i:ℕ)<a then 1 else 0)) := by
  have hp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hu : (a:ℝ) ≤ k := Nat.cast_le.mpr (show a≤k by omega)
  have hv : (k:ℝ) ≤ 2*a := by exact_mod_cast (show k≤2*a by omega)
  have hi : ((i:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Fin.isLt i).le
  by_cases h : (i:ℕ)<a
  · rw [ramp,if_pos h,if_pos h]
    apply (max_eq_left _).symm
    have h1 : (a:ℝ)/k ≤ 1 := by rw [div_le_iff₀ hp,one_mul]; exact hu
    apply le_trans (sub_nonpos.mpr h1)
    positivity
  · rw [ramp,if_neg h,if_neg h,sub_zero]
    apply (max_eq_right _).symm
    exact div_le_div_of_nonneg_right (by linarith only [hi,hv]) hp.le

/-- A lower bound for every pair of permutations and all zero-sum
integer transfers. It exceeds both baseline branches at c=1 and s=4/7.
The inequality is multiplied through by the width k. -/
theorem arbitrary_transfers (k : ℕ) (hk : 19 ≤ k)
    (π τ : Equiv.Perm (Fin k)) (ξ u : Fin k → ℤ)
    (hξ : ∑ i,ξ i = 0) (hu : ∑ i,u i = 0) :
    let H := ((k*k/4:ℕ):ℝ)
    let target := 23*H/14 - 3*(k:ℝ)/28 - 2
    11*H/7 < target ∧
    target ≤ (k:ℝ) * ∑ i,
      max (moved k ξ u i + ramp k (firstHeight k) (π i))
        (ramp k (lastHeight k) (τ i)) := by
  have hk' : 0 < k := by omega
  have par := width_parity k
  obtain ⟨fa,fb,_⟩ := shapes k hk
  obtain ⟨ha,hl,ha',hpa⟩ := shape_data k (firstHeight k) fa
  obtain ⟨hb,ht,hb',hpb⟩ := shape_data k (lastHeight k) fb
  obtain ⟨hea,heb,_⟩ := phase_data k hk
  have hp : 0 ≤ ((k%7:ℕ):ℝ)/7 ∧ ((k%7:ℕ):ℝ)/7 ≤ 1 := by
    have hp' : ((k%7:ℕ):ℝ) ≤ 7 := by exact_mod_cast (show k%7 ≤ 7 by omega)
    exact ⟨by positivity,by linarith⟩
  have frame := shifted_lists k _ _ _ _ hk' ha hb hl ht ha' hb'
    _ _ _ hp hpa hpb hea heb (moved k ξ u) π τ (moved_sum k hk ξ u hξ hu)
    (moved_residue k hk ξ u)
  have residue := correction_bound k
  change loss ((middle k:ℝ)-19*(k:ℝ)/28) ((k%2:ℕ):ℝ) (((k%7:ℕ):ℝ)/7)
    - 23*((k%2:ℕ):ℝ)/56 ≤ 2 at residue
  dsimp only
  constructor
  · have hk19 : (19:ℝ) ≤ k := by exact_mod_cast hk
    have hp' : ((k%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show k%2 ≤ 1 by omega)
    nlinarith only [par,hk19,hp',sq_nonneg ((k:ℝ)-19)]
  · linarith only [frame,residue,par]

#print axioms ramp_is_profile
#print axioms arbitrary_transfers

/-- The two profile indices and the difference residue all belong to
the allowed list, and the initial difference has mean zero and range at
most 4/7. -/
theorem input_bounds (k : ℕ) (hk : 19 ≤ k) :
    firstHeight k < k ∧ lastHeight k < k ∧ moveResidue k < k ∧
    (∑ i, moved k 0 0 i) = 0 ∧
    ∀ i j, moved k 0 0 i - moved k 0 0 j ≤ 4/7 := by
  obtain ⟨ha,hb,_⟩ := shapes k hk
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · unfold moveResidue
    omega
  · exact moved_sum k hk 0 0 (by simp) (by simp)
  · intro i j
    unfold moved
    by_cases hi : (i:ℕ)<moveResidue k <;> by_cases hj : (j:ℕ)<moveResidue k <;>
      simp only [hi,hj,if_true,if_false,Pi.zero_apply,Int.cast_zero] <;> linarith

/-- The unscaled form of the lower estimate with h=floor(k²/4)/k. -/
theorem normalized_lower (k : ℕ) (hk : 19 ≤ k)
    (π τ : Equiv.Perm (Fin k)) (ξ u : Fin k → ℤ)
    (hξ : ∑ i,ξ i = 0) (hu : ∑ i,u i = 0) :
    let h := ((k*k/4:ℕ):ℝ)/k
    let price := 23*h/14 - 3/28 - 2/(k:ℝ)
    max (11*h/7) (3*h/2) < price ∧
    price ≤ ∑ i, max (moved k ξ u i + ramp k (firstHeight k) (π i))
      (ramp k (lastHeight k) (τ i)) := by
  have hp : (0:ℝ)<k := Nat.cast_pos.mpr (by omega)
  let H := ((k*k/4:ℕ):ℝ)
  let h := H/(k:ℝ)
  have h0 : 0 ≤ h := by dsimp only [h,H]; positivity
  have hH : (k:ℝ)*h = H := mul_div_cancel₀ _ hp.ne'
  have eq : (k:ℝ)*(23*h/14 - 3/28 - 2/(k:ℝ)) = 23*H/14 - 3*(k:ℝ)/28 - 2 := by
    rw [mul_sub,mul_div_cancel₀ _ hp.ne']
    linarith only [hH]
  have eq' : (k:ℝ)*(11*h/7) = 11*H/7 := by linarith only [hH]
  obtain ⟨base,cost⟩ := arbitrary_transfers k hk π τ ξ u hξ hu
  change 11*H/7 < 23*H/14 - 3*(k:ℝ)/28 - 2 at base
  rw [←eq',←eq] at base
  change max (11*h/7) (3*h/2) < 23*h/14 - 3/28 - 2/(k:ℝ) ∧ _
  constructor
  · rw [max_eq_left (show 3*h/2 ≤ 11*h/7 by linarith only [h0])]
    exact lt_of_mul_lt_mul_left base hp.le
  · apply le_of_mul_le_mul_left _ hp
    rw [eq]
    exact cost

#print axioms input_bounds
#print axioms normalized_lower

end
end ManySites.Transfer
