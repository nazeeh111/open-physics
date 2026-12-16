import Q733.Lower

/-! Every omitted test can fail on exactly three columns, as well as
on four. Scalarity can be recovered from the three coordinate sections
through the first column. -/
namespace Q733.Binary
noncomputable section
open Matrix
open scoped Matrix
set_option maxHeartbeats 700000

def sections : Fin 3 → Fin 3 → Fin 4 := ![![0,1,2],![0,1,3],![0,2,3]]

lemma sections_inj (a : Fin 3) : Function.Injective (sections a) := by
  have h : ∀ a i j, sections a i = sections a j → i=j := by decide +kernel
  exact fun i j => h a i j

lemma sections_cover : ∀ i j : Fin 4, ∃ a b c,
    sections a 0 = 0 ∧ sections a b = i ∧ sections a c = j := by
  decide +kernel

lemma scalar_sections {V : Frame 4} {e : Label}
    (hs : ∀ a, detected (subframe V (sections a)) e) :
    detected V e := by
  refine ⟨cut V (W e) 0 0, ?_⟩
  ext i j
  obtain ⟨a,b,c,h0,hb,hc⟩ := sections_cover i j
  obtain ⟨z,zt⟩ := hs a
  have m (x y : Fin 3) :
      cut V (W e) (sections a x) (sections a y) =
        if x=y then z else 0 := by
    rw [← subframe_cut,zt,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
      mul_ite,mul_one,mul_zero]
  have v := m 0 0
  rw [h0,if_pos rfl] at v
  rw [← hb,← hc,m,v,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  simp only [(sections_inj a).eq_iff,mul_ite,mul_one,mul_zero]

theorem three_exactly_one (e : Label) (hl : 1 ≤ wt e) (hu : wt e ≤ 2) :
    ∃ V : Frame 3, Vᴴ * V = 1 ∧ Almost V e ∧ ¬ detected V e := by
  obtain ⟨V,hV,hc,hn⟩ := deletion_witness e hl hu
  have hm : ¬ ∀ a, detected (subframe V (sections a)) e :=
    fun h => hn (scalar_sections h)
  obtain ⟨a,ha⟩ := not_forall.mp hm
  exact ⟨subframe V (sections a),subframe_isometry hV (sections_inj a),
    fun p l u he => subframe_detected (sections_inj a) (hc p l u he), ha⟩

end
end Q733.Binary
