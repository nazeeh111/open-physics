import PQSP.Pivot

/-! Squared Vandermonde objective for two complementary sets. -/
noncomputable section
namespace PQSP.Exchange
open Finset

variable {ι : Type*} [DecidableEq ι]

def row (z : ι → ℂ) (s : Finset ι) (u : ℂ) := ∏ i ∈ s, ‖u-z i‖
def entry (z : ι → ℂ) (i j : ι) : ℝ := if i = j then 1 else ‖z i-z j‖
def volume (z : ι → ℂ) (s : Finset ι) := ∏ i ∈ s, ∏ j ∈ s, entry z i j

variable {z : ι → ℂ} {s : Finset ι}

omit [DecidableEq ι] in
theorem row_pos (hz : Function.Injective z) {i : ι} (hi : i ∉ s) : 0 < row z s (z i) := by
  apply prod_pos
  exact fun j hj => norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hi ((hz h).symm ▸ hj)))

lemma volume_pos (hz : Function.Injective z) (s : Finset ι) : 0 < volume z s := by
  refine prod_pos fun i _ => prod_pos fun j _ => ?_
  unfold entry
  split
  · exact one_pos
  next h => exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h' => h (hz h')))

theorem volume_insert (z : ι → ℂ) {i : ι} (h : i ∉ s) :
    volume z (insert i s) = volume z s * row z s (z i)^2 := by
  have h1 : ∏ j ∈ s, entry z i j = row z s (z i) := by
    exact prod_congr rfl fun j hj => if_neg (show i ≠ j from fun e => h (e.symm ▸ hj))
  have h2 : ∏ j ∈ s, entry z j i = row z s (z i) := by
    refine prod_congr rfl fun j hj => ?_
    rw [entry,if_neg (show j ≠ i by rintro rfl; contradiction),norm_sub_rev]
  unfold volume
  rw [prod_insert h,prod_insert h,entry,if_pos rfl,one_mul,h1]
  simp_rw [prod_insert h]
  rw [prod_mul_distrib,h2,sq]
  ac_rfl

variable [Fintype ι]

lemma exchange_volume {A : Finset ι} (hz : Function.Injective z)
    (hmax : ∀ C : Finset ι, C.card=A.card →
      volume z C * volume z Cᶜ ≤ volume z A * volume z Aᶜ)
    {i j : ι} (hi : i ∈ A) (hj : j ∈ Aᶜ) :
    row z (A.erase i) (z j) * row z (Aᶜ.erase j) (z i) ≤
      row z (A.erase i) (z i) * row z (Aᶜ.erase j) (z j) := by
  let L := A.erase i
  let R := Aᶜ.erase j
  have e : i ≠ j := by rintro rfl; exact mem_compl.mp hj hi
  have hl : j ∉ L := fun h => mem_compl.mp hj (mem_of_mem_erase h)
  have hr : i ∉ R := fun h => mem_compl.mp (mem_of_mem_erase h) hi
  have hi' : i ∉ L := by simp [L,R]
  have hj' : j ∉ R := by simp [L,R]
  have hc : (insert j L)ᶜ = insert i R := by
    ext a
    by_cases ai : a = i
    · subst a; simp [e,L]
    by_cases aj : a = j
    · subst a; simp [e.symm,R]
    simp [L,R,ai,aj]
  have H := hmax (insert j L) (by rw [card_insert_of_not_mem hl]; exact card_erase_add_one hi)
  have hA : volume z A = volume z L * row z L (z i)^2 := by
    simpa only [L,insert_erase hi] using volume_insert z hi'
  have hB : volume z Aᶜ = volume z R * row z R (z j)^2 := by
    simpa only [R,insert_erase hj] using volume_insert z hj'
  rw [hc,volume_insert z hl,volume_insert z hr,hA,hB] at H
  have hh : (row z L (z j)*row z R (z i))^2 ≤ (row z L (z i)*row z R (z j))^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos (volume_pos hz L) (volume_pos hz R))
    rw [mul_pow,mul_pow]
    convert H using 1 <;> ac_rfl
  exact le_of_sq_le_sq hh (mul_pos (row_pos hz hi') (row_pos hz hj')).le

theorem exists_exchange (hz : Function.Injective z) (m : ℕ) (hm : m ≤ Fintype.card ι) :
    ∃ A : Finset ι, A.card=m ∧ ∀ i ∈ A, ∀ j ∈ Aᶜ,
       row z (A.erase i) (z j)*row z (Aᶜ.erase j) (z i) ≤
         row z (A.erase i) (z i)*row z (Aᶜ.erase j) (z j) := by
  obtain ⟨U,_,hc⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (by simpa using hm : m ≤ (univ : Finset ι).card)
  let T := (univ : Finset (Finset ι)).filter (fun s => s.card = m)
  have hT : T.Nonempty := ⟨U,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  obtain ⟨A,hA,h⟩ := exists_max_image T (fun C => volume z C * volume z Cᶜ) hT
  have e := (mem_filter.mp hA).2
  refine ⟨A,e,fun i hi j hj => exchange_volume hz ?_ hi hj⟩
  intro C hC
  exact h C (mem_filter.mpr ⟨mem_univ _,hC.trans e⟩)

end PQSP.Exchange
