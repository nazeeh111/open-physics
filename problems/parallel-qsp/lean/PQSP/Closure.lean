import PQSP.Threads

/-! Closedness of the existence of a good fixed-size split. Maximizers can vary with the input. -/
noncomputable section
namespace PQSP.Exchange
open Finset Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev UnitSegment := Set.Icc (-1:ℝ) 1

def Good (z : ι → ℂ) (A : Finset ι) (K : ℝ) :=
  ∀ x y : UnitSegment, ∃ t : UnitSegment,
    values z A x * values z Aᶜ y ≤ K * values z univ t

omit [Fintype ι] [DecidableEq ι] in
lemma values_cont {T : Type*} [TopologicalSpace T] {z : T → ι → ℂ} {x : T → ℝ}
    (A : Finset ι) (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun p => values (z p) A (x p)) := by
  unfold values
  exact continuous_finset_prod A fun i _ =>
    ((Complex.continuous_ofReal.comp hx).sub ((continuous_apply i).comp hz)).norm

lemma good_closed (A : Finset ι) (K : ℝ) : IsClosed {z : ι → ℂ | Good z A K} := by
  unfold Good
  rw [Set.setOf_forall]
  refine isClosed_iInter fun x => ?_
  rw [Set.setOf_forall]
  refine isClosed_iInter fun y => ?_
  let S := {p : (ι → ℂ) × UnitSegment |
    values p.1 A x * values p.1 Aᶜ y ≤ K * values p.1 univ p.2}
  have hs : IsClosed S := by
    refine isClosed_le ?_ ?_
    · exact (values_cont A continuous_fst (continuous_const (y := (x:ℝ)))).mul
        (values_cont Aᶜ continuous_fst (continuous_const (y := (y:ℝ))))
    · exact continuous_const.mul (values_cont univ continuous_fst
        (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace S hs using 1
  ext z
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨(z,t),ht,rfl⟩
  · rintro ⟨⟨p,t⟩,hp,rfl⟩
    exact ⟨t,hp⟩

lemma good_split_closed (m : ℕ) (K : ℝ) :
    IsClosed {z : ι → ℂ | ∃ A : Finset ι, A.card = m ∧ Good z A K} := by
  rw [Set.setOf_exists]
  refine isClosed_iUnion_of_finite fun A => ?_
  by_cases h : A.card = m
  · simpa only [h,true_and] using good_closed A K
  · simp [h]

private lemma avoid (a b : ℝ) (ha : a ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), b+t*a ≠ 0 := by
  by_cases hb : b = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hb,zero_add]
    exact mul_ne_zero (ne_of_gt ht) ha
  · have h : Continuous (fun t : ℝ => b+t*a) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (h.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_ne (by simpa using hb)

theorem generic_to_all {m : ℕ} {K : ℝ}
    (h : ∀ z : ι → ℂ, Function.Injective z → (∀ i, (z i).im ≠ 0) →
        ∃ A : Finset ι, A.card = m ∧ Good z A K) (z : ι → ℂ) :
    ∃ A : Finset ι, A.card = m ∧ Good z A K := by
  let w (i : ι) : ℝ := ((Fintype.equivFin ι i).val:ℝ)+1
  have hw : Function.Injective w := by
    intro i j hij
    apply (Fintype.equivFin ι).injective
    apply Fin.ext
    exact Nat.cast_injective (add_right_cancel hij : ((Fintype.equivFin ι i).val:ℝ) =
      (Fintype.equivFin ι j).val)
  let u (t : ℝ) (i : ι) : ℂ := z i + ((t*w i:ℝ):ℂ)*Complex.I
  have im (t : ℝ) (i : ι) : (u t i).im = (z i).im + t*w i := by simp [u]
  have hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hci : Continuous (fun t => u t i) :=
      continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)).mul continuous_const)
    simpa [u] using (hci.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ (univ : Finset ι), (u t i).im ≠ 0 := by
    refine (Finset.eventually_all _).mpr fun i _ => ?_
    simp_rw [im]
    exact avoid _ _ (by unfold w; positivity)
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ (univ : Finset ι), ∀ j ∈ (univ : Finset ι),
      u t i = u t j → i = j := by
    refine (Finset.eventually_all _).mpr fun i _ => (Finset.eventually_all _).mpr fun j _ => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    filter_upwards [avoid (w i-w j) ((z i).im-(z j).im)
      (sub_ne_zero.mpr (fun he => hij (hw he)))] with t ht
    intro eq
    have e := congrArg Complex.im eq
    rw [im,im] at e
    exact (ht (by linarith)).elim
  apply (good_split_closed (ι := ι) m K).mem_of_tendsto hu
  filter_upwards [hn,hd] with t h1 h2
  exact h (u t) (fun {i j} he => h2 i (mem_univ _) j (mem_univ _) he) (fun i => h1 _ (mem_univ i))

end PQSP.Exchange
