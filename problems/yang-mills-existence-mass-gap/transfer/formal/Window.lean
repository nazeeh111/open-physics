import Ratios
import Mathlib.Tactic.Ring

/-! Finite windows of raw readings with signed energy differences.
The observations can depend on the length of the window. Control of
the physical sequence is needed only at fixed lags. -/
noncomputable section
namespace YangMills.Window
open YangMills.Ratios

def errors (r : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => r * errors r e m + e m

theorem iterated (u e : ℕ → ℝ) (p r B : ℝ) (n : ℕ)
    (hp : p < 1) (hr : 0 ≤ r) (hpr : (1-p)*r=p)
    (init : u 0 ≤ B)
    (localstep : ∀ i < n, u (i+1) ≤ p*(u i + u (i+1))+(1-p)*e i) :
    u n ≤ r^n*B+errors r e n := by
  induction n with
  | zero => simpa [errors] using init
  | succ n ih =>
    have a := ih (fun i hi => localstep i (by omega))
    have b : u (n+1) ≤ r*u n+e n := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
      rw [mul_add,← mul_assoc,hpr]
      linarith only [localstep n (by omega)]
    rw [pow_succ',errors]
    linarith only [b,mul_le_mul_of_nonneg_left a hr]

theorem endcost (x : ℕ → ℝ) (n l : ℕ) (B : ℝ)
    (hl : 0 < l) (lower : 0 ≤ x (n+1)) (upper : x (n+1+l) ≤ B)
    (conv : ∀ i < l, 0 ≤ Dec (Dec x) (n+i)) :
    -(Dec x (n+1)) ≤ B / (l:ℝ) := by
  have m (k : ℕ) (hk : k < l) : Dec x (n+1+k) ≤ Dec x (n+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := conv (k+1) hk
      change 0 ≤ Dec x (n+(k+1)) - Dec x (n+(k+1)+1) at h
      rw [show n+(k+1)=n+1+k by omega] at h
      rw [← Nat.add_assoc]
      exact (sub_nonneg.mp h).trans (ih (by omega))
  have acc (k : ℕ) (hk : k ≤ l) :
      -(Dec x (n+1)) * (k:ℝ) ≤ x (n+1+k) - x (n+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      have a := m k (by omega)
      unfold Dec at *
      linarith only [a,ih (by omega)]
  rw [le_div_iff₀ (by exact_mod_cast hl : (0:ℝ)<l)]
  linarith only [acc l le_rfl,lower,upper]

/-- A finite certificate. u holds the successive prediction losses.
The index l counts unused steps after n+1. -/
structure Test (x : ℕ → ℝ) (p r : ℝ) (n l : ℕ) (B : ℝ)
    (u e : ℕ → ℝ) : Prop where
  steps : 0 < l
  lower : 0 ≤ x (n+1)
  upper : x (n+1+l) ≤ B
  convex : ∀ i < l, 0 ≤ Dec (Dec x) (n+i)
  initial : u 0 ≤ B
  ends : Dec x n ≤ u n
  localstep : ∀ i < n, u (i+1) ≤ p*(u i+u (i+1))+(1-p)*e i

theorem finite {x u e : ℕ → ℝ} {p r B : ℝ} {n l : ℕ}
    (hp : p < 1) (hr : 0 ≤ r) (hpr : (1-p)*r=p)
    (t : Test x p r n l B u e) :
    Dec (Dec x) n ≤ r^n*B + errors r e n + B/(l:ℝ) := by
  have a := endcost x n l B t.steps t.lower t.upper t.convex
  have b := iterated u e p r B n hp hr hpr t.initial t.localstep
  change Dec x n - Dec x (n+1) ≤ _
  linarith only [a,b,t.ends]

/-- Finite propagation of a strictly violating ratio. No higher
moments beyond the window need exist. -/
theorem grow (z : ℕ → ℝ) {q : ℝ} (hq : 0 < q)
    (k j : ℕ) {a : ℝ} (ha : 0 < a)
    (pos : 0 ≤ z j) (start : a < z (j+1)) (violate : q*z j < z (j+1))
    (shape : ∀ i < k, z (j+i+1)^2 ≤ z (j+i)*z (j+i+2)) :
    q^k*a < z (j+k+1) := by
  induction k generalizing j a with
  | zero => simpa using start
  | succ k ih =>
    have h := shape 0 (Nat.succ_pos _)
    change z (j+1)^2 ≤ z j * z (j+2) at h
    have h1 := lt_trans ha start
    have h0 : 0 < z j := by
      rcases pos.eq_or_lt with h0|h0
      · rw [← h0, zero_mul] at h
        exact False.elim (not_lt_of_ge h (sq_pos_of_pos h1))
      · exact h0
    have next : q*z (j+1) < z (j+1+1) := by
      apply lt_of_mul_lt_mul_left _ h0.le
      change z j*(q*z (j+1)) < z j*z (j+2)
      linarith only [h,mul_lt_mul_of_pos_right violate h1]
    have ls : ∀ i < k, z (j+1+i+1)^2 ≤ z (j+1+i)*z (j+1+i+2) := by
      intro i hi
      rw [show j+1+i = j+(i+1) by omega]
      exact shape _ (by omega)
    rw [pow_succ,mul_assoc,show j+k.succ=j+1+k by omega]
    exact ih (j+1) (mul_pos hq ha) h1.le
      ((mul_lt_mul_of_pos_left start hq).trans next) next ls

/-- This acceptance condition has no uniform bound on the size B of
the probe. For each requested tolerance one can use a different
finite curve, length, initial loss and list of defects. The last
constraint is only on those costs. -/
def Windows (d : ℕ → ℝ) (p r : ℝ) : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, r < q →
    ∃ (k l : ℕ) (B : ℝ) (x u e : ℕ → ℝ),
       Test x p r (j+k+1) l B u e ∧
       0 ≤ Dec (Dec x) j ∧
       Dec (Dec x) j ≤ Dec d j + ε ∧
       Dec d (j+1) ≤ Dec (Dec x) (j+1) + ε ∧
       (∀ i < k, Dec (Dec x) (j+i+1)^2 ≤ Dec (Dec x) (j+i)*Dec (Dec x) (j+i+2)) ∧
       r^(j+k+1)*B+errors r e (j+k+1)+B/(l:ℝ) ≤ q^k*ε

theorem second {d : ℕ → ℝ} {p r : ℝ} (hp : p < 1) (hr : 0 < r)
    (hpr : (1-p)*r=p) (win : Windows d p r) (j : ℕ) :
    Dec d (j+1) ≤ r * Dec d j := by
  have hn : 0 ≤ Dec d j := by
    by_contra! h
    obtain ⟨_,_,_,_,_,_,_,h1,h2,_⟩ :=
      win j (-(Dec d j)/2) (by linarith) (r+1) (by linarith)
    linarith only [h1,h2,h]
  by_contra! bad
  obtain ⟨q,hq,hgap⟩ : ∃ q : ℝ, r < q ∧ q * Dec d j < Dec d (j+1) := by
    rcases hn.eq_or_lt with h|h
    · rw [← h, mul_zero] at bad
      exact ⟨r+1,by linarith,by rw [← h,mul_zero]; exact bad⟩
    obtain ⟨q,h1,h2⟩ := exists_between ((lt_div_iff₀ h).mpr bad)
    exact ⟨q,h1,(lt_div_iff₀ h).mp h2⟩
  let ε := (Dec d (j+1) - q*Dec d j) / (q+2)
  have hq' := hr.trans hq
  have he : 0 < ε := div_pos (sub_pos.mpr hgap) (by linarith)
  have budget : ε * (q+2) = Dec d (j+1) - q*Dec d j :=
    div_mul_cancel₀ _ (by linarith : q+2≠0)
  obtain ⟨k,l,B,x,u,e,t,pos,up,low,shape,cost⟩ := win j ε he q hq
  have start : ε < Dec (Dec x) (j+1) := by
    linarith only [low,budget,he,mul_pos hq' he,mul_nonneg hq'.le hn]
  have violation : q * Dec (Dec x) j < Dec (Dec x) (j+1) := by
    linarith only [low,budget,he,mul_le_mul_of_nonneg_left up hq'.le]
  exact not_lt_of_ge ((finite hp hr.le hpr t).trans cost)
    (grow (Dec (Dec x)) hq' k j he pos start violation shape)

/-- Sum the second-difference bound by propagating any positive
defect of the first-difference inequality out to all later steps. -/
theorem first {d : ℕ → ℝ} {p r : ℝ} (hp : p < 1) (hr : 0 < r)
    (hpr : (1-p)*r=p) (win : Windows d p r)
    (pos : ∀ i, 0 ≤ d i)
    (tail : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∃ i ≥ j, d (i+1) < ε) (j : ℕ) :
    d (j+1) ≤ r * d j := by
  by_contra! bad
  obtain ⟨i,hi,small⟩ := tail j _ (sub_pos.mpr bad)
  have forward (n : ℕ) (h : j ≤ n) :
      d (j+1)-r*d j ≤ d (n+1)-r*d n := by
    induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      have v := second hp hr hpr win n
      unfold Dec at v
      linarith only [ih,v]
  linarith only [small,forward i hi,mul_nonneg hr.le (pos i)]

end YangMills.Window

#print axioms YangMills.Window.iterated
#print axioms YangMills.Window.endcost
#print axioms YangMills.Window.finite
#print axioms YangMills.Window.grow
#print axioms YangMills.Window.second
#print axioms YangMills.Window.first

namespace YangMills.Window
open YangMills.Ratios Finset

variable {I : Type*} [Fintype I]

def moments (x w : I → ℝ) (k : ℕ) := ∑ i, w i * x i ^ k

/-- The coefficient is nonnegative for positive moment ratios on either
side of 1. The first difference alone does not have this property. -/
theorem absweights (x w : I → ℝ) :
    Dec (Dec (moments x w)) = moments x (fun i => w i * (1-x i)^2) := by
  funext k
  unfold Dec moments
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [pow_succ]
  ring

theorem logconvex (x w : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) :
    LogConvex (moments x w) := by
  have hp (n : ℕ) : 0 ≤ moments x w n :=
    sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (hx i) n))
  refine ⟨hp,fun k => ?_⟩
  have row (i j : I) :
      2*((w i*x i^(k+1))*(w j*x j^(k+1))) ≤
        (w i*x i^k)*(w j*x j^(k+2))+(w i*x i^(k+2))*(w j*x j^k) := by
    have v := mul_nonneg
      (mul_nonneg (mul_nonneg (hw i) (pow_nonneg (hx i) k))
        (mul_nonneg (hw j) (pow_nonneg (hx j) k)))
      (sq_nonneg (x i-x j))
    simp only [pow_succ]
    linarith only [v]
  have h := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => row i j))
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at h
  unfold moments
  linarith only [h]

theorem second_shape (x w : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hw : ∀ i, 0 ≤ w i) :
    LogConvex (Dec (Dec (moments x w))) := by
  rw [absweights]
  exact logconvex x _ hx (fun i => mul_nonneg (hw i) (sq_nonneg _))

/-- Bounded nonnegative first-difference sums force arbitrarily small
terms arbitrarily far out. -/
theorem small_terms {d : ℕ → ℝ} (pos : ∀ i, 0 ≤ d i)
    (B : ℝ) (bound : ∀ n, ∑ i ∈ range n, d i ≤ B)
    (j : ℕ) (ε : ℝ) (he : 0 < ε) : ∃ i ≥ j, d (i+1) < ε := by
  by_contra! bad
  obtain ⟨k,hk⟩ := exists_nat_gt (B/ε)
  have incr (n : ℕ) :
      (n:ℝ)*ε ≤ ∑ i ∈ range (j+1+n), d i := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact sum_nonneg (fun i _ => pos i)
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc,sum_range_succ]
      apply add_le_add ih
      rw [show j+1+n=j+n+1 by omega]
      exact bad _ (by omega)
  exact not_lt_of_ge ((incr k).trans (bound _)) ((div_lt_iff₀ he).mp hk)

end YangMills.Window
#print axioms YangMills.Window.absweights
#print axioms YangMills.Window.logconvex
#print axioms YangMills.Window.second_shape
#print axioms YangMills.Window.small_terms
