import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# Reserving occurrences

A geometric reserve pays on every interval containing many dangerous
occurrences. A second reserve dominates each remaining quadratic
deficit. Overlap of the three lists of large coefficients is allowed.
-/

noncomputable section
open Finset Real
namespace Alignment
namespace Vanish

def shape (a b c x : ℝ) := a*(1-x)+b*x+c*x*(1-x)

def curve (a b c : ℝ) : Polynomial ℝ :=
  Polynomial.C a + Polynomial.C (b-a+c)*Polynomial.X - Polynomial.C c*Polynomial.X^2

theorem curve_eval (a b c x : ℝ) : (curve a b c).eval x = shape a b c x := by
  simp only [curve,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow,shape]
  ring

theorem curve_degree (a b c : ℝ) : (curve a b c).natDegree ≤ 2 := by
  open Polynomial in
    unfold curve
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
      · simp
      · simp
    · refine natDegree_mul_le.trans ?_
      simp

theorem shape_nonneg {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : x ≤ 1) : 0 ≤ shape a b c x :=
  add_nonneg (add_nonneg (mul_nonneg ha (sub_nonneg.mpr hy)) (mul_nonneg hb hx))
    (mul_nonneg (mul_nonneg hc hx) (sub_nonneg.mpr hy))

theorem largest (n : ℕ) (I : Finset ℕ) (a : ℕ → ℝ) :
    ∃ F ⊆ I, F.card ≤ n ∧ ∀ i ∈ I, i ∉ F → n*a i ≤ ∑ j ∈ F, a j := by
  induction n generalizing I with
  | zero => exact ⟨∅,empty_subset _,by simp,fun _ _ _ => by simp⟩
  | succ n ih =>
    rcases I.eq_empty_or_nonempty with h|h
    · subst I
      exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨j,hj,top⟩ := exists_max_image I a h
    obtain ⟨F,sub,size,e⟩ := ih (I.erase j)
    have outside : j ∉ F := fun t => (mem_erase.mp (sub t)).1 rfl
    refine ⟨insert j F,insert_subset hj (sub.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_not_mem outside]
      omega
    intro i hi t
    have f : i ∉ F := fun u => t (mem_insert_of_mem u)
    have ij : i ≠ j := fun u => t (mem_insert.mpr (Or.inl u))
    have b := e i (mem_erase.mpr ⟨ij,hi⟩) f
    rw [sum_insert outside,Nat.cast_add,Nat.cast_one]
    linarith only [b,top i hi]

variable {I : Finset ℕ} {a b c : ℕ → ℝ}

theorem enlarge {G F : Finset ℕ} (h : F ⊆ G) (g : G ⊆ I)
    (ha : ∀ i ∈ I, 0 ≤ a i) : ∑ i ∈ F, a i ≤ ∑ i ∈ G, a i :=
  sum_le_sum_of_subset_of_nonneg h (fun i hi _ => ha i (g hi))

theorem coefficient_reserve (ha : ∀ i ∈ I, 0 ≤ a i) (hb : ∀ i ∈ I, 0 ≤ b i)
    (hc : ∀ i ∈ I, 0 ≤ c i) :
    ∃ G ⊆ I, G.card ≤ 168 ∧
      ∀ i ∈ I, i ∉ G → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        56*shape (a i) (b i) (c i) x ≤ ∑ j ∈ G, shape (a j) (b j) (c j) x := by
  obtain ⟨A,sa,ca,pa⟩ := largest 56 I a
  obtain ⟨B,sb,cb,pb⟩ := largest 56 I b
  obtain ⟨C,sc,cc,pc⟩ := largest 56 I c
  let G := A ∪ B ∪ C
  have ag : A ⊆ G := subset_union_left.trans subset_union_left
  have bg : B ⊆ G := subset_union_right.trans subset_union_left
  have cg : C ⊆ G := subset_union_right
  have gi : G ⊆ I := union_subset (union_subset sa sb) sc
  refine ⟨G,gi,?_,?_⟩
  · unfold G
    have h := card_union_le A B
    have h' := card_union_le (A ∪ B) C
    omega
  intro i hi f x hx hy
  have ax := (pa i hi (fun u => f (ag u))).trans (enlarge ag gi ha)
  have bx := (pb i hi (fun u => f (bg u))).trans (enlarge bg gi hb)
  have cx := (pc i hi (fun u => f (cg u))).trans (enlarge cg gi hc)
  norm_num only [Nat.cast_ofNat] at ax bx cx
  have v := sub_nonneg.mpr hy
  have r := mul_le_mul_of_nonneg_right ax v
  have s := mul_le_mul_of_nonneg_right bx hx
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cx hx) v
  unfold shape
  simp_rw [sum_add_distrib,← sum_mul]
  linarith only [r,s,t]

def InCell (j : ℕ) (x : ℝ) : Prop := j ≤ 8*x ∧ 8*x ≤ (j:ℝ)+1

theorem covered {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    ∃ j ∈ range 8, InCell j x := by
  by_cases h : x = 1
  · exact ⟨7,by simp,by subst x; norm_num [InCell]⟩
  have a := Nat.floor_le (show 0 ≤ 8*x by linarith only [hx])
  have b := Nat.lt_floor_add_one (8*x)
  have f : ⌊8*x⌋₊ < 8 := by
    exact_mod_cast (show (⌊8*x⌋₊:ℝ) < 8 by linarith only [a,hy.lt_of_ne h])
  exact ⟨_,mem_range.mpr f,a,b.le⟩

theorem cell_interval {j : ℕ} (hj : j ∈ range 8) {x : ℝ} (h : InCell j x) :
    0 ≤ x ∧ x ≤ 1 := by
  have v : (j:ℝ) ≤ 7 := by
    have t : j < 8 := mem_range.mp hj
    exact_mod_cast (show j ≤ 7 by omega)
  exact ⟨by linarith only [h.1,(Nat.cast_nonneg j : (0:ℝ) ≤ j)], by linarith only [h.2,v]⟩

theorem cell_gap {j : ℕ} {x y : ℝ} (a : InCell j x) (b : InCell j y) :
    |x-y| ≤ 1/8 := by
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem cells (I : Finset ℕ) (g : ℕ → ℝ → ℝ) (B : ℕ)
    (lip : ∀ i ∈ I, ∀ x y : ℝ, g i x - g i y ≤ 2*|x-y|) :
    ∃ A ⊆ I, A.card ≤ 8*B ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (∃ F ⊆ A, F.card = B ∧ ∀ i ∈ F, g i x ≤ 3/4) ∨
      (∀ i ∈ I, i ∉ A → 1/2 ≤ g i x) := by
  classical
  let U (j : ℕ) := I.filter fun i => ∃ y, InCell j y ∧ g i y < 1/2
  have pick : ∀ j : ℕ, ∃ F ⊆ U j, F.card ≤ B ∧ (F.card = B ∨ F = U j) := by
    intro j
    rcases le_total B (U j).card with h|h
    · obtain ⟨F,s,c⟩ := exists_subset_card_eq h
      exact ⟨F,s,c.le,Or.inl c⟩
    · exact ⟨U j,Subset.rfl,h,Or.inr rfl⟩
  choose F sub card e using pick
  let A := (range 8).biUnion F
  have incl : ∀ j ∈ range 8, F j ⊆ A := fun j hj i hi => mem_biUnion.mpr ⟨j,hj,hi⟩
  refine ⟨A,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,u⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp (sub j u)).1
  · simpa only [card_range] using card_biUnion_le_card_mul (range 8) F B (fun j _ => card j)
  intro x hx hy
  obtain ⟨j,hj,r⟩ := covered hx hy
  rcases e j with c|c
  · refine Or.inl ⟨F j,incl j hj,c,?_⟩
    intro i hi
    obtain ⟨y,u,h⟩ := (mem_filter.mp (sub j hi)).2
    linarith only [h,cell_gap r u,lip i (mem_filter.mp (sub j hi)).1 x y]
  · right
    intro i hi ha
    apply le_of_not_gt
    intro lt
    have h : i ∈ U j := mem_filter.mpr ⟨hi,x,r,lt⟩
    rw [← c] at h
    exact ha (incl j hj h)

end Vanish
end Alignment
