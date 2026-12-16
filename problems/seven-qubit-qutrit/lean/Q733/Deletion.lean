import Q733.Rotate
import Q733.Examples

/-! Exact extremal dimension after any one of the 210 tests is dropped. -/
namespace Q733.Binary
noncomputable section
open Matrix Graph
open scoped Matrix
set_option maxHeartbeats 550000

lemma attain_example (b : Bool) : Attain (exception b) :=
  ⟨exampleV b,example_isometry b,all_other b⟩

lemma attain_single (i : Site) (a : Fin 3) : Attain (atSite i a) := by
  apply turn_attain (a:=axisTurn a) (i:=i)
  rw [turn_axis]
  have he : Equiv.swap 6 i 6 = i := Equiv.swap_apply_left _ _
  exact permutation_attain _ (permutation_site _ 6 i 0 he) (attain_example false)

lemma attain_pair (i j : Site) (a b : Fin 3) (h : i ≠ j) :
    Attain (atSite i a + atSite j b) := by
  apply turn_attain (a:=axisTurn a) (i:=i)
  rw [turn_pair a b i j h,add_comm]
  apply turn_attain (a:=axisTurn b) (i:=j)
  rw [turn_pair b 0 j i h.symm,add_comm]
  obtain ⟨e,h₁,h₂⟩ := perm_two (by decide : (1:Site) ≠ 2) h
  apply permutation_attain e _ (attain_example true)
  rw [permutation_add,permutation_site e 1 i 0 h₁,permutation_site e 2 j 0 h₂]
  rfl

theorem deletion_witness (e : Label) (hl : 1 ≤ wt e) (hu : wt e ≤ 2) :
    ∃ V : Frame 4, Vᴴ*V = 1 ∧ Almost V e ∧ ¬detected V e := by
  have hatt : Attain e := by
    rcases (show wt e=1 ∨ wt e=2 by omega) with hw|hw
    · obtain ⟨i,a,rfl⟩ := weight1_form hw
      exact attain_single i a
    · obtain ⟨i,a,j,b,h,rfl⟩ := weight2_form hw
      exact attain_pair i j a b h
  obtain ⟨V,hV,hc⟩ := hatt
  refine ⟨V,hV,hc,?_⟩
  intro h
  have hf (p : Label) (l : 1 ≤ wt p) (u : wt p ≤ 2) : detected V p := by
    by_cases a : p = e
    · exact a.symm ▸ h
    exact hc p l u a
  exact (by decide : ¬ 4 ≤ 3) (all_tests hV hf)

def dimensions (e : Label) : Set ℕ := {k | ∃ V : Frame k, Vᴴ*V=1 ∧ Almost V e}

theorem maximum_after_deletion (e : Label) (hl : 1 ≤ wt e) (hu : wt e ≤ 2) :
    IsGreatest (dimensions e) 4 := by
  constructor
  · obtain ⟨V,hV,hc,_⟩ := deletion_witness e hl hu
    exact ⟨V,hV,hc⟩
  · intro k hk
    obtain ⟨V,hV,hc⟩ := hk
    exact all_but_one hV e hc

end
end Q733.Binary
