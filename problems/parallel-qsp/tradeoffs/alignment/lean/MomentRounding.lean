import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Descending moment rounding

An occurrence is indexed by a natural number in a finite set. A unit of
integral weight never moves again. For each order t we record an exact
fractional representative differing from the final choice on at most
(t+1)^2 occurrences. The same choice works for all real arguments.
-/

noncomputable section
open Finset
namespace Alignment
namespace Vanish

def Cube (I : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1

def active (I : Finset ℕ) (w : ℕ → ℝ) : Finset ℕ :=
  I.filter fun i => 0 < w i ∧ w i < 1

def Locked (I : Finset ℕ) (w v : ℕ → ℝ) : Prop :=
  ∀ i ∈ I, i ∉ active I w → v i = w i

def Match (I : Finset ℕ) (B : ℕ → ℕ → ℝ) (m : ℕ) (w v : ℕ → ℝ) : Prop :=
  ∀ j < m, ∑ i ∈ I, v i * B i j = ∑ i ∈ I, w i * B i j

variable {i : ℕ} {I J : Finset ℕ} {w v u : ℕ → ℝ} {m d : ℕ} {B : ℕ → ℕ → ℝ}

theorem locked_trans (a : Locked I w u) (b : Locked I u v) : Locked I w v := by
  intro i hi h
  have e := a i hi h
  have f : i ∉ active I u := by
    unfold active at h ⊢
    simpa only [mem_filter,e] using h
  exact (b i hi f).trans e

theorem direction (B : ℕ → ℕ → ℝ) (h : m < J.card) :
    ∃ z : ℕ → ℝ, (∀ i ∉ J, z i = 0) ∧ (∃ i ∈ J, z i ≠ 0) ∧
      ∀ j < m, ∑ i ∈ J, z i * B i j = 0 := by
  classical
  let A : J → Fin m → ℝ := fun i j => B i.val j.val
  have dep : ¬LinearIndependent ℝ A := by
    intro independent
    have e := independent.fintype_card_le_finrank
    rw [Fintype.card_coe,Module.finrank_pi,Fintype.card_fin] at e
    exact (not_le_of_gt h) e
  obtain ⟨y,e,p,hp⟩ := Fintype.not_linearIndependent_iff.mp dep
  let z (i : ℕ) := if h : i ∈ J then y ⟨i,h⟩ else 0
  refine ⟨z,fun i hi => dif_neg hi,⟨p.val,p.property,?_⟩,?_⟩
  · simpa [z,p.property] using hp
  · intro j hj
    have t := congrFun e (⟨j,hj⟩ : Fin m)
    rw [sum_apply] at t
    rw [← sum_attach J (fun i => z i * B i j),attach_eq_univ]
    simpa [A,z,Pi.smul_apply,smul_eq_mul] using t

def travel (x z : ℝ) : ℝ := if 0 < z then (1-x)/z else x/(-z)

theorem travel_pos {x z : ℝ} (hx : 0 < x) (hy : x < 1) (hz : z ≠ 0) :
    0 < travel x z := by
  rcases lt_or_gt_of_ne hz with h|h
  · rw [travel,if_neg (not_lt.mpr h.le)]
    exact div_pos hx (neg_pos.mpr h)
  · rw [travel,if_pos h]
    exact div_pos (sub_pos.mpr hy) h

theorem motion {x z a : ℝ} (hx : 0 < x) (hy : x < 1) (hz : z ≠ 0)
    (ha : 0 ≤ a) (h : a ≤ travel x z) : 0 ≤ x+a*z ∧ x+a*z ≤ 1 := by
  rcases lt_or_gt_of_ne hz with b|b
  · rw [travel,if_neg (not_lt.mpr b.le)] at h
    have e := (le_div_iff₀ (neg_pos.mpr b)).mp h
    exact ⟨by linarith only [e],
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha b.le)).trans hy.le⟩
  · rw [travel,if_pos b] at h
    have e := (le_div_iff₀ b).mp h
    exact ⟨add_nonneg hx.le (mul_nonneg ha b.le),by linarith only [e]⟩

theorem contact (x : ℝ) {z : ℝ} (hz : z ≠ 0) :
    x + travel x z * z = 0 ∨ x + travel x z * z = 1 := by
  by_cases h : 0 < z
  · right
    rw [travel,if_pos h,div_mul_cancel₀ _ hz]
    ring
  · left
    rw [travel,if_neg h,div_neg_eq_neg_div,neg_mul,div_mul_cancel₀ _ hz]
    ring

theorem reduce_once (B : ℕ → ℕ → ℝ) (hw : Cube I w) (h : m < (active I w).card) :
    ∃ u : ℕ → ℝ, Cube I u ∧ Locked I w u ∧ Match I B m w u ∧
      (active I u).card < (active I w).card := by
  classical
  obtain ⟨z,hz,⟨p,hp,zp⟩,he⟩ := direction B h
  let U := (active I w).filter fun i => z i ≠ 0
  obtain ⟨b,hb,hmin⟩ := exists_min_image U (fun i => travel (w i) (z i))
    ⟨p,mem_filter.mpr ⟨hp,zp⟩⟩
  obtain ⟨iB,zB⟩ := mem_filter.mp hb
  obtain ⟨_,lB,rB⟩ := mem_filter.mp iB
  let a := travel (w b) (z b)
  have ha : 0 ≤ a := (travel_pos lB rB zB).le
  let v i := w i+a*z i
  have lock : Locked I w v := by
    intro i _ hi
    simp [v,hz i hi]
  refine ⟨v,?_,lock,?_,?_⟩
  · intro i hi
    by_cases z0 : z i = 0
    · simpa [v,z0] using hw i hi
    have io : i ∈ active I w := by
      by_contra h'
      exact z0 (hz i h')
    obtain ⟨_,l,r⟩ := mem_filter.mp io
    exact motion l r z0 ha (hmin i (mem_filter.mpr ⟨io,z0⟩))
  · intro j hj
    have e : ∑ i ∈ I, z i*B i j = 0 := by
      rw [← sum_subset (show active I w ⊆ I from filter_subset _ _)
        (fun i _ hi => by rw [hz i hi,zero_mul])]
      exact he j hj
    unfold v
    simp_rw [add_mul,mul_assoc a]
    rw [sum_add_distrib,← mul_sum,e,mul_zero,add_zero]
  · apply card_lt_card
    constructor
    · intro i hi
      obtain ⟨a',lo,up⟩ := mem_filter.mp hi
      by_contra notmem
      rw [lock i a' notmem] at lo up
      exact notmem (mem_filter.mpr ⟨a',lo,up⟩)
    · intro sub
      obtain ⟨_,lo,up⟩ := mem_filter.mp (sub iB)
      rcases contact (w b) zB with e|e
      · exact lo.ne (show v b = 0 from e).symm
      · exact up.ne (show v b = 1 from e)

theorem reduce_stage (I : Finset ℕ) (B : ℕ → ℕ → ℝ) (m : ℕ)
    (w : ℕ → ℝ) (hw : Cube I w) :
    ∃ u : ℕ → ℝ, Cube I u ∧ Locked I w u ∧ Match I B m w u ∧
      (active I u).card ≤ m := by
  suffices ∀ n : ℕ, ∀ z, Cube I z → (active I z).card ≤ n →
      ∃ u : ℕ → ℝ, Cube I u ∧ Locked I z u ∧ Match I B m z u ∧
        (active I u).card ≤ m from this _ w hw le_rfl
  intro n
  induction n with
  | zero =>
    intro z hz k
    exact ⟨z,hz,fun _ _ _ => rfl,fun _ _ => rfl,by omega⟩
  | succ n ih =>
    intro z hz k
    rcases le_or_gt (active I z).card m with h|h
    · exact ⟨z,hz,fun _ _ _ => rfl,fun _ _ => rfl,h⟩
    obtain ⟨v,hv,lock,eq,d⟩ := reduce_once B hz h
    obtain ⟨u,hu,lu,eu,c⟩ := ih v hv (by omega)
    exact ⟨u,hu,locked_trans lock lu,fun j hj => (eu j hj).trans (eq j hj),c⟩

theorem staircase (I : Finset ℕ) (B : ℕ → ℕ → ℝ) (d : ℕ)
    (w : ℕ → ℝ) (hw : Cube I w) :
    ∃ v, Cube I v ∧ Locked I w v ∧ Match I B 1 w v ∧ (active I v).card ≤ 1 ∧
      ∀ t ≤ d, ∃ u, Cube I u ∧ Locked I u v ∧ Match I B ((t+1)^2) w u ∧
        (active I u).card ≤ (t+1)^2 := by
  induction d generalizing w with
  | zero =>
    obtain ⟨v,hv,l,e,c⟩ := reduce_stage I B 1 w hw
    refine ⟨v,hv,l,e,c,?_⟩
    intro t ht
    have h : t = 0 := by omega
    subst t
    exact ⟨v,hv,fun _ _ _ => rfl,e,c⟩
  | succ d ih =>
    obtain ⟨u,hu,l,e,c⟩ := reduce_stage I B ((d+1+1)^2) w hw
    obtain ⟨v,hv,l',e',c',a⟩ := ih u hu
    refine ⟨v,hv,locked_trans l l',?_,c',?_⟩
    · intro j hj
      exact (e' j hj).trans (e j (by have u := Nat.pow_le_pow_left (show 1 ≤ d+1+1 by omega) 2; norm_num at u; omega))
    intro t ht
    rcases eq_or_lt_of_le ht with rfl|t'
    · exact ⟨u,hu,l',e,c⟩
    obtain ⟨b,hb,lb,eb,cb⟩ := a t (by omega)
    refine ⟨b,hb,lb,?_,cb⟩
    intro j hj
    exact (eb j hj).trans (e j (lt_of_lt_of_le hj (Nat.pow_le_pow_left (by omega) _)))

theorem locked_zero (hw : Cube I w) (hi : i ∈ I) (h : i ∉ active I w)
    (hne : w i ≠ 1) : w i = 0 := by
  obtain ⟨a,b⟩ := hw i hi
  exact le_antisymm (le_of_not_gt fun e => h (mem_filter.mpr ⟨hi,e,b.lt_of_ne hne⟩)) a

theorem integral_last (hw : Cube I w) (c : (active I w).card ≤ 1)
    {p : ℕ} (s : ∑ i ∈ I, w i = (p:ℝ)) :
    active I w = ∅ := by
  by_contra he
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr he
  let F := I.filter fun i => w i = 1
  have aI := (mem_filter.mp ha).1
  obtain ⟨lo,up⟩ := (mem_filter.mp ha).2
  have e : ∑ i ∈ I, (if w i = 1 then (1:ℝ) else 0) = (F.card:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have v : ∑ i ∈ I, (w i - if w i = 1 then 1 else 0) = w a := by
    rw [sum_eq_single_of_mem a aI]
    · rw [if_neg up.ne,sub_zero]
    · intro i hi h
      have la : i ∉ active I w := fun u => h (card_le_one_iff.mp c u ha)
      by_cases t : w i = 1
      · rw [if_pos t, t,sub_self]
      · rw [if_neg t,locked_zero hw hi la t,sub_zero]
  rw [sum_sub_distrib,s,e] at v
  have left : F.card < p := by exact_mod_cast (show (F.card:ℝ) < p by linarith)
  have right : p < F.card+1 := by exact_mod_cast (show (p:ℝ) < F.card+1 by linarith)
  omega

/-- Slots t² through t²+2t contain the coefficients of the t-th power. -/
def slot (P : ℕ → Polynomial ℝ) (i r : ℕ) : ℝ :=
  (P i ^ r.sqrt).coeff (r-r.sqrt^2)

theorem slot_eq (P : ℕ → Polynomial ℝ) (i t j : ℕ) (hj : j ≤ 2*t) :
    slot P i (t^2+j) = (P i^t).coeff j := by
  unfold slot
  rw [Nat.sqrt_add_eq' t (show j ≤ t+t by omega),Nat.add_sub_cancel_left]

theorem slot_zero (P : ℕ → Polynomial ℝ) (i : ℕ) : slot P i 0 = 1 := by
  have h := slot_eq P i 0 0 (by omega)
  simpa using h

theorem power_moment {P : ℕ → Polynomial ℝ}
    (hp : ∀ i ∈ I, (P i).natDegree ≤ 2) {t : ℕ}
    (h : Match I (slot P) ((t+1)^2) w u) (x : ℝ) :
    ∑ i ∈ I, u i * ((P i).eval x)^t = ∑ i ∈ I, w i * ((P i).eval x)^t := by
  let C (i j : ℕ) := (P i^t).coeff j
  have coeff : ∀ j ∈ range (2*t+1), ∑ i ∈ I, u i * C i j = ∑ i ∈ I, w i * C i j := by
    intro j hj
    have a := mem_range.mp hj
    have b := h (t^2+j) (by nlinarith only [a])
    simp_rw [slot_eq P _ t j (by omega)] at b
    exact b
  have expand : ∀ v : ℕ → ℝ, ∑ i ∈ I, v i*((P i).eval x)^t =
      ∑ j ∈ range (2*t+1), (∑ i ∈ I, v i*C i j)*x^j := by
    intro v
    simp_rw [sum_mul]
    rw [sum_comm (s := range (2*t+1))]
    refine sum_congr rfl ?_
    intro i hi
    have hdeg : (P i^t).natDegree < 2*t+1 := by
      rw [Polynomial.natDegree_pow]
      nlinarith only [hp i hi]
    rw [← Polynomial.eval_pow,Polynomial.eval_eq_sum_range' hdeg,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    exact (mul_assoc _ _ _).symm
  rw [expand,expand]
  exact sum_congr rfl fun j hj => by rw [coeff j hj]

theorem discrepancy {f : ℕ → ℝ} {L : ℝ}
    (hu : Cube I u) (hv : Cube I v) (h : Locked I u v)
    (hf : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ L) :
    |(∑ i ∈ I, v i * f i) - ∑ i ∈ I, u i * f i| ≤ (active I u).card * L := by
  let g i := v i * f i - u i * f i
  have e : ∑ i ∈ active I u, g i = ∑ i ∈ I, g i := by
    exact sum_subset (filter_subset _ _) fun i hi a => by unfold g; rw [h i hi a,sub_self]
  rw [← sum_sub_distrib,← e]
  refine (abs_sum_le_sum_abs g _).trans ?_
  have bound : ∀ i ∈ active I u, |g i| ≤ L := by
    intro i hi
    have a := (mem_filter.mp hi).1
    obtain ⟨f0,f1⟩ := hf i a
    obtain ⟨x,y⟩ := hu i a
    obtain ⟨z,p⟩ := hv i a
    have c := mul_nonneg x f0
    have d := mul_nonneg z f0
    have t := (mul_le_of_le_one_left f0 y).trans f1
    have r := (mul_le_of_le_one_left f0 p).trans f1
    unfold g
    rw [abs_le]
    constructor <;> linarith only [c,d,t,r]
  refine (sum_le_sum bound).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]

theorem power_bound {y M : ℝ} (hy : 0 ≤ y) (h : y ≤ 3/4) (hm : y ≤ M) (t : ℕ) :
    y^(t+1) ≤ (3/4)^t*M := by
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hy h t) hm hy (pow_nonneg (by norm_num) _)

/-- An exact-cardinality selection controls every order at every
admissible test x with one choice of the selected set. -/
theorem rounded_moments (P : ℕ → Polynomial ℝ)
    (hp : ∀ i ∈ I, (P i).natDegree ≤ 2)
    (hw : Cube I w) {p : ℕ} (s : ∑ i ∈ I, w i = (p:ℝ)) (d : ℕ) :
    ∃ F ⊆ I, F.card = p ∧
      ∀ t < d, ∀ x M : ℝ, 0 ≤ M →
      (∀ i ∈ I, 0 ≤ (P i).eval x ∧ (P i).eval x ≤ 3/4 ∧ (P i).eval x ≤ M) →
      |(∑ i ∈ F, ((P i).eval x)^(t+1)) -
       ∑ i ∈ I, w i * ((P i).eval x)^(t+1)| ≤ ((t:ℝ)+2)^2 * ((3/4)^t * M) := by
  obtain ⟨v,hv,_,m,cv,h⟩ := staircase I (slot P) d w hw
  have e := m 0 (by omega)
  simp_rw [slot_zero,mul_one] at e
  have h0 := integral_last hv cv (e.trans s)
  let F := I.filter fun i => v i = 1
  have fe : ∀ f : ℕ → ℝ, ∑ i ∈ F, f i = ∑ i ∈ I, v i * f i := by
    intro f
    unfold F
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro i hi
    by_cases b : v i = 1
    · rw [if_pos b,b,one_mul]
    · rw [if_neg b,locked_zero hv hi (by rw [h0]; simp) b, zero_mul]
  refine ⟨F,filter_subset _ _,?_,?_⟩
  · have a := fe (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at a
    exact_mod_cast a.trans (e.trans s)
  · intro t ht x M hm hy
    obtain ⟨u,hu,lock,eq,cu⟩ := h (t+1) ht
    rw [fe,← power_moment hp eq x]
    have hL : 0 ≤ (3/4:ℝ)^t*M := mul_nonneg (pow_nonneg (by norm_num) _) hm
    have c : ((active I u).card:ℝ) ≤ ((t:ℝ)+2)^2 := by
      exact_mod_cast (show (active I u).card ≤ (t+2)^2 from cu)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right c hL)
    refine discrepancy hu hv lock ?_
    intro i hi
    obtain ⟨f0,f1,f2⟩ := hy i hi
    exact ⟨pow_nonneg f0 _,power_bound f0 f1 f2 t⟩

end Vanish
end Alignment
