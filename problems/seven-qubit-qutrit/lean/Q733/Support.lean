import Q733.Labels
import Mathlib.Data.Finset.Card

/-! Parametrization of the tests by one or two distinct sites. -/
namespace Q733.Binary
open Finset
set_option maxHeartbeats 550000

def active (p : Label) := univ.filter fun i => cell p i = 1

lemma active_card (p : Label) : (active p).card = wt p := by
  simp only [active,Finset.card_filter, wt]
  apply Finset.sum_congr rfl
  intro i _
  unfold cell
  split <;> simp

lemma inactive {p : Label} {i : Site} (h : i ∉ active p) :
    p.1 i = 0 ∧ p.2 i = 0 := by
  by_contra he
  apply h
  exact mem_filter.mpr ⟨mem_univ _,if_neg he⟩

lemma axis_of_cell {p : Label} {i : Site} (h : i ∈ active p) :
    ∃ a, axes a = (p.1 i, p.2 i) := by
  have lemma1 : ∀ x y : Bit, ¬(x=0 ∧ y=0) → ∃ a, axes a = (x,y) := by decide +kernel
  apply lemma1
  intro eq
  have q := (mem_filter.mp h).2
  rw [cell, if_pos eq] at q
  exact Nat.zero_ne_one q

lemma weight1_form {p : Label} (hw : wt p = 1) :
    ∃ i a, p = atSite i a := by
  obtain ⟨i,h⟩ := card_eq_one.mp ((active_card p).trans hw)
  obtain ⟨a,ha⟩ := axis_of_cell (p:=p) (i:=i) (by simp [h])
  refine ⟨i,a,?_⟩
  have eq (k : Site) : (p.1 k,p.2 k) =
      ((atSite i a).1 k,(atSite i a).2 k) := by
    by_cases hz : k=i
    · subst k
      exact ha.symm.trans (read_site i a).symm
    have he := inactive (p:=p) (i:=k) (by simp [h,hz])
    simp [atSite,Pi.single_apply,hz,he]
  exact Prod.ext (funext fun k => congrArg Prod.fst (eq k))
    (funext fun k => congrArg Prod.snd (eq k))

lemma weight2_form {p : Label} (hw : wt p = 2) :
    ∃ i a j b, i≠j ∧ p = atSite i a + atSite j b := by
  obtain ⟨i,j,hij,h⟩ := card_eq_two.mp ((active_card p).trans hw)
  obtain ⟨a,ha⟩ := axis_of_cell (p:=p) (i:=i) (by simp [h])
  obtain ⟨b,hb⟩ := axis_of_cell (p:=p) (i:=j) (by simp [h])
  refine ⟨i,a,j,b,hij,?_⟩
  have eq (k : Site) : (p.1 k,p.2 k) =
      ((atSite i a+atSite j b).1 k,(atSite i a+atSite j b).2 k) := by
    by_cases hi : k=i
    · subst k
      exact ha.symm.trans (read_left hij a b).symm
    by_cases hj : k=j
    · subst k
      rw [add_comm]
      exact hb.symm.trans (read_left hij.symm b a).symm
    have he := inactive (p:=p) (i:=k) (by simp [h,hi,hj])
    simp [atSite,Pi.single_apply,hi,hj,he]
  exact Prod.ext (funext fun k => congrArg Prod.fst (eq k))
    (funext fun k => congrArg Prod.snd (eq k))

end Q733.Binary
