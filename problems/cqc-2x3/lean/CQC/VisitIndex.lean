import Std

/-! A finite table may use the same entry many times. Checking the
reconstructed rows and their set of indices identifies a universal
condition on the table with a condition on all of the visits. -/
namespace CQC.Cover.Boxes.Recorded.Index

variable {n : Nat}

def mask : List (Fin n) → Nat
  | [] => 0
  | i :: tail => (2 ^ i.val) ||| mask tail

def complete (ids : List (List (Fin n))) : Bool :=
  decide (mask ids.flatten = 2^n-1)

theorem bit (l : List (Fin n)) (i : Fin n) :
    (mask l).testBit i.val = true ↔ i ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons j l ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      ih,List.mem_cons]
    exact or_congr ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩ Iff.rfl

theorem listed {ids : List (List (Fin n))} (h : complete ids = true) (i : Fin n) :
    i ∈ ids.flatten := by
  rw [complete,decide_eq_true_eq] at h
  rw [← bit,h,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact i.isLt

theorem visits {α β : Type} {ids : List (List (Fin n))} {table : Fin n → α}
    {route : List β} {row : β → List α}
    (h : complete ids = true) (same : ids.map (List.map table) = route.map row)
    (P : α → Prop) :
    (∀ i, P (table i)) ↔ ∀ s ∈ route, ∀ r ∈ row s, P r := by
  constructor
  · intro ok s hs r hr
    have mem : row s ∈ route.map row := List.mem_map_of_mem hs
    rw [← same] at mem
    obtain ⟨v,_,hv⟩ := List.mem_map.mp mem
    rw [← hv] at hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact ok i
  intro ok i
  obtain ⟨v,hv,hi⟩ := List.mem_flatten.mp (listed h i)
  have mem : v.map table ∈ ids.map (List.map table) := List.mem_map_of_mem hv
  rw [same] at mem
  obtain ⟨s,hs,he⟩ := List.mem_map.mp mem
  apply ok s hs
  rw [he]
  exact List.mem_map_of_mem hi

end CQC.Cover.Boxes.Recorded.Index
