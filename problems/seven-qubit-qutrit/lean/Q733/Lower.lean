import Q733.Deletion

/-! Two isometric columns satisfying all tests and three columns for
each relaxed list. The three-column assertion imposes no condition on
the deleted label. -/
namespace Q733.Binary
noncomputable section
open Matrix Graph
open scoped Matrix
set_option maxHeartbeats 700000

variable {k l : ℕ}

def subframe (V : Frame k) (f : Fin l → Fin k) : Frame l :=
  Matrix.of fun x j => V x (f j)

lemma subframe_cut (V : Frame k) (f : Fin l → Fin k) (p : Label) (i j : Fin l) :
    cut (subframe V f) (W p) i j = cut V (W p) (f i) (f j) := by
  rw [cut_entry,cut_entry]
  rfl

lemma subframe_scalar {V : Frame k} {f : Fin l → Fin k} (hf : Function.Injective f)
    {p : Label} {c : ℂ} (hc : cut V (W p) = c • (1 : Square k)) :
    cut (subframe V f) (W p) = c • (1 : Square l) := by
  ext i j
  simp only [subframe_cut,hc,Matrix.smul_apply,Matrix.one_apply,hf.eq_iff]

lemma subframe_isometry {V : Frame k} {f : Fin l → Fin k}
    (hv : Vᴴ*V=1) (hf : Function.Injective f) :
    (subframe V f)ᴴ * subframe V f = 1 := by
  have hc : cut V (W 0) = (1:ℂ) • (1 : Square k) := by
    rw [W_zero,cut,Matrix.mul_one,one_smul,hv]
  simpa only [cut,W_zero,Matrix.mul_one,one_smul] using subframe_scalar hf hc

lemma subframe_detected {V : Frame k} {f : Fin l → Fin k} (hf : Function.Injective f)
    {p : Label} (h : detected V p) : detected (subframe V f) p := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,subframe_scalar hf hc⟩

theorem three_after_deletion (e : Label) (hl : 1 ≤ wt e) (hu : wt e ≤ 2) :
    ∃ V : Frame 3, Vᴴ*V = 1 ∧ Almost V e := by
  obtain ⟨V,hV,hc,_⟩ := deletion_witness e hl hu
  let f := fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin 4)
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun j : Fin 4 => j.val) h)
  exact ⟨subframe V f,subframe_isometry hV inj,
    fun p l u he => subframe_detected inj (hc p l u he)⟩

def firstLast : Fin 2 → Fin 4 := ![0,3]

lemma firstLast_inj : Function.Injective firstLast := by
  have h : ∀ i j, firstLast i = firstLast j → i=j := by decide +kernel
  exact fun i j => h i j

def twoCols : Frame 2 := subframe (exampleV false) firstLast

lemma omitted_scalar : detected twoCols (exception false) := by
  have hs : shift (edges false) (exception false) = 0 := by
    have h : ∀ i, shift (edges false) (exception false) i = 0 := by decide +kernel
    exact funext h
  have hz : ∀ i, char ((codes false ∘ firstLast) i) (exception false).1 = 1 := by
    intro i
    have e : (exception false).1 = Pi.single 6 (1:Bit) := by
      have hu : ∀ k, (exception false).1 k = (Pi.single 6 (1:Bit) : Ket) k := by decide +kernel
      exact funext hu
    have t : ∀ j, (codes false ∘ firstLast) j 6 = 0 := by decide +kernel
    rw [e,char_swap,char_single,t,mul_zero,sign_zero]
  change detected (frame (edges false) (codes false ∘ firstLast)) (exception false)
  exact ⟨_,diagonal ((inj_codes false).comp firstLast_inj) hs hz⟩

theorem two_columns : twoColsᴴ * twoCols = 1 ∧
    ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected twoCols p := by
  refine ⟨subframe_isometry (example_isometry false) firstLast_inj,?_⟩
  intro p hl hu
  by_cases he : p = exception false
  · rw [he]
    exact omitted_scalar
  exact subframe_detected firstLast_inj (all_other false p hl hu he)

def fullDimensions : Set ℕ := {m | ∃ V : Frame m, Vᴴ*V=1 ∧
    ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p}

/-- This is a bound, leaving the choice between two and three open. -/
theorem two_or_three : IsGreatest fullDimensions 2 ∨ IsGreatest fullDimensions 3 := by
  have b : ∀ m, m ∈ fullDimensions → m ≤ 3 := by
    intro m hm
    obtain ⟨V,hV,hc⟩ := hm
    exact all_tests hV hc
  by_cases ht : 3 ∈ fullDimensions
  · exact Or.inr ⟨ht,fun m h => b m h⟩
  left
  refine ⟨⟨twoCols,two_columns⟩,?_⟩
  intro m hm
  have hr := b m hm
  have hn : m ≠ 3 := fun h => ht (h ▸ hm)
  omega

end
end Q733.Binary
