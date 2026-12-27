import PQSP.Volume

/-! Choose an equitable partition maximizing the product of squared
Vandermonde determinants. Only one-object exchanges are needed later. -/
noncomputable section
open Finset PQSP.Exchange
namespace Tradeoffs.Exchange

variable {ι : Type} [Fintype ι] {k q : ℕ}

def cell (c : ι → Fin k) (j : Fin k) := univ.filter fun i => c i = j

@[simp] theorem belongs {c : ι → Fin k} {j : Fin k} {i : ι} :
    i ∈ cell c j ↔ c i = j := by simp [cell]

def Full (c : ι → Fin k) (q : ℕ) := ∀ j, (cell c j).card = q

theorem separate (c : ι → Fin k) {i j : Fin k} (h : i ≠ j) :
    Disjoint (cell c i) (cell c j) := by
  exact disjoint_left.mpr fun _ hi hj => h ((belongs.mp hi).symm.trans (belongs.mp hj))

theorem partition_exists (h : Fintype.card ι = k*q) :
    ∃ c : ι → Fin k, Full c q := by
  let e : ι ≃ Fin k × Fin q := Fintype.equivOfCardEq (by simp [h])
  let c := fun i => (e i).1
  refine ⟨c,fun j => ?_⟩
  have hh : (cell c j).card = (univ : Finset (Fin q)).card := by
    refine card_bij (fun i _ => (e i).2) (fun i _ => mem_univ _) ?_ ?_
    · intro u hu v hv h2
      exact e.injective (Prod.ext ((belongs.mp hu).trans (belongs.mp hv).symm) h2)
    · intro t _
      refine ⟨e.symm (j,t),belongs.mpr ?_,?_⟩ <;> simp [c]
  simpa using hh

variable [DecidableEq ι] {z : ι → ℂ} {c : ι → Fin k}

def Stable (z : ι → ℂ) (c : ι → Fin k) :=
  ∀ i j, i ≠ j → ∀ a ∈ cell c i, ∀ b ∈ cell c j,
    row z ((cell c i).erase a) (z b) * row z ((cell c j).erase b) (z a) ≤
      row z ((cell c i).erase a) (z a) * row z ((cell c j).erase b) (z b)

private lemma remove_two {f g : Fin k → ℝ} {i j : Fin k}
    (h : i ≠ j) (pos : ∀ a, 0 < f a)
    (agrees : ∀ a, a ≠ i → a ≠ j → f a = g a) (le : ∏ a, g a ≤ ∏ a, f a) :
    g i * g j ≤ f i * f j := by
  let t := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := by simp [h.symm]
  have eq : (∏ a ∈ t, g a) = ∏ a ∈ t, f a := by
    exact prod_congr rfl fun a ha =>
      (agrees a (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1).symm
  rw [← mul_prod_erase univ g (mem_univ i),← mul_prod_erase univ f (mem_univ i),
      ← mul_prod_erase _ g hj,← mul_prod_erase _ f hj,← mul_assoc,← mul_assoc] at le
  rw [eq] at le
  exact le_of_mul_le_mul_right le (prod_pos fun a _ => pos a)

theorem stable_exists (hz : Function.Injective z) (h : Fintype.card ι = k*q) :
    ∃ c : ι → Fin k, Full c q ∧ Stable z c := by
  classical
  let S := (univ : Finset (ι → Fin k)).filter fun c => Full c q
  obtain ⟨c₀,h₀⟩ := partition_exists h
  have hS : S.Nonempty := ⟨c₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  obtain ⟨c,hc,best⟩ := exists_max_image S (fun c => ∏ i, volume z (cell c i)) hS
  have hf : Full c q := (mem_filter.mp hc).2
  refine ⟨c,hf,?_⟩
  intro i j hij a ha b hb
  let f (r : ι) := if r = a then j else if r = b then i else c r
  let A := (cell c i).erase a
  let B := (cell c j).erase b
  have hca := belongs.mp ha
  have hcb := belongs.mp hb
  have hab : a ≠ b := by rintro rfl; exact hij (hca.symm.trans hcb)
  have e1 : cell f i = insert b A := by
    ext u
    by_cases eq : u = a
    · subst u; simp [f,A,hij.symm,hab]
    by_cases e : u = b
    · subst u; simp [f,hab.symm]
    simp [A,f,eq,e]
  have e2 : cell f j = insert a B := by
    ext u
    by_cases eq : u = a
    · subst u; simp [f]
    by_cases e : u = b
    · subst u; simp [f,B,hij,hab.symm]
    simp [B,f,eq,e]
  have other (l : Fin k) (hi : l ≠ i) (hj : l ≠ j) : cell c l = cell f l := by
    ext u
    by_cases eq : u = a
    · subst u; simp [f,hca,hi.symm,hj.symm]
    by_cases e : u = b
    · subst u; simp [f,hab.symm,hcb,hi.symm,hj.symm]
    simp [f,eq,e]
  have h1 : b ∉ A := fun hmem => disjoint_left.mp (separate c hij) (mem_of_mem_erase hmem) hb
  have h2 : a ∉ B := fun hmem => disjoint_left.mp (separate c hij) ha (mem_of_mem_erase hmem)
  have h3 : a ∉ A := by simp [A]
  have h4 : b ∉ B := by simp [B]
  have hgood : Full f q := by
    intro l
    by_cases hi : l = i
    · rw [hi,e1,card_insert_of_not_mem h1,card_erase_add_one ha,hf]
    by_cases hj : l = j
    · rw [hj,e2,card_insert_of_not_mem h2,card_erase_add_one hb,hf]
    rw [← other l hi hj,hf]
  have e := remove_two (f := fun i => volume z (cell c i))
    (g := fun i => volume z (cell f i)) hij
    (fun _ => volume_pos hz _) (fun l hi hj => congrArg (volume z) (other l hi hj))
    (best f (mem_filter.mpr ⟨mem_univ _,hgood⟩))
  have ce1 : volume z (cell c i) = volume z A * row z A (z a)^2 := by
    simpa only [A,insert_erase ha] using volume_insert z h3
  have ce2 : volume z (cell c j) = volume z B * row z B (z b)^2 := by
    simpa only [B,insert_erase hb] using volume_insert z h4
  dsimp only at e
  rw [e1,e2,volume_insert z h1,volume_insert z h2,ce1,ce2] at e
  have hh : (row z A (z b)*row z B (z a))^2 ≤ (row z A (z a)*row z B (z b))^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos (volume_pos hz A) (volume_pos hz B))
    rw [mul_pow,mul_pow]
    convert e using 1 <;> ac_rfl
  exact le_of_sq_le_sq hh (mul_pos (row_pos hz h3) (row_pos hz h4)).le

end Tradeoffs.Exchange
