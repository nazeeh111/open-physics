import CQC.CoverSlices
import CQC.CoverReadout

/-! The entropy inequality for two pinches with transverse block structure,
proved from a single input matrix. The two conditional spectra are constructed
in the proof. All entropy terms are in bits. -/

noncomputable section
namespace CQC.Cover.Physical
open Matrix CQC.Entropy Finset
open scoped Matrix ComplexOrder Kronecker InnerProductSpace ComplexConjugate

open CQC.Entropy.Pinch

variable {ι J K : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

variable {e : J × K ≃ ι} {D W U : Frame ι} {M : Mat ι} {d : ι → ℝ}

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem Adapted.index (h : Adapted e D W M) {i j : ι}
    (a : ⟪frameONB W j,frameONB D i⟫_ℂ ≠ 0) :
    (e.symm i).1 = (e.symm j).1 := by
  apply h.sector i j
  rw [← frameONB_inner, ← inner_conj_symm]
  exact fun eq => a (by simpa using congrArg (fun z : ℂ => conj z) eq)

omit [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] in
theorem Adapted.aligned (h : Adapted e D W M) (hu : Resolves M U d) :
    Aligned (left (frameONB U) (frameONB W)) d (left (frameONB W) (frameONB D)) := by
  intro i j k hj hk hjk
  have hj' := h.sector i j (by rw [← frameONB_inner]; exact hj)
  have hk' := h.sector i k (by rw [← frameONB_inner]; exact hk)
  have hz := h.diagonal k j (hk'.symm.trans hj') (Ne.symm hjk)
  rw [← spectral_entry hu] at hz
  simp only [Pinch.col, Pinch.left, inner_conj_symm]
  exact (sum_congr rfl (fun r _ => congrArg ((d r : ℂ) * ·) (mul_comm _ _))).trans hz

theorem cross_entropy {L N : Type*} [Fintype L] [Fintype N]
    [DecidableEq L] [DecidableEq N]
    (e : J × K ≃ ι) (f : L × N ≃ ι) (D : Frame ι) (hm : M.PosSemidef)
    (sep : ∀ i j, (e.symm i).1 = (e.symm j).1 →
      (f.symm i).1 = (f.symm j).1 → i = j) :
    bits (observed D M) + vonNeumann M ≤
      (∑ j, vonNeumann (slab e D M j)) + ∑ l, vonNeumann (slab f D M l) := by
  obtain ⟨U,d,hu,hd⟩ := state_spectrum hm
  obtain ⟨V,hv,tv⟩ := block_frames e D hm
  obtain ⟨W,hw,tw⟩ := block_frames f D hm
  have tr : Transverse (frameONB V) (frameONB W) (frameONB D) := by
    intro i k j b h1 h2 h3 h4
    apply sep
    · exact (hv.index h3).trans (hv.index h4).symm
    · rw [frameONB_inner] at h1 h2
      exact (hw.sector i j h1).trans (hw.sector k j h2).symm
  have he := entropy_square (frameONB U) (frameONB V) (frameONB W) (frameONB D)
    hd (hv.aligned hu) (hw.aligned hu) tr
  rw [born_observed hu,born_observed hu,born_observed hu,tv,tw] at he
  rwa [entropy_eq hm.isHermitian hu]

omit [Nonempty ι] [Fintype J] [Fintype K] [DecidableEq K] in
theorem Adapted.resolve {N : Mat ι} (h : Adapted e D W M)
    (hm : M.PosSemidef)
    (hn : ∀ i j, coordinates D N i j =
      if (e.symm i).1 = (e.symm j).1 then coordinates D M i j else 0) :
    Resolves N W (observed W M) := by
  let T := star (D : Mat ι) * (W : Mat ι)
  have ht (Y : Mat ι) : coordinates W Y = star T * coordinates D Y * T := by
    unfold T
    rw [Matrix.star_mul,star_star]
    simp only [coordinates,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D : Mat ι), onto, one_mul,
      ← Matrix.mul_assoc (D : Mat ι), onto, one_mul]
  have ht' (Y : Mat ι) (i j : ι) : coordinates W Y i j =
      ∑ b, (∑ a, star (T a i) * coordinates D Y a b) * T b j := by
    rw [ht]
    simp only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply]
  have key (i j : ι) : coordinates W N i j =
      if (e.symm i).1 = (e.symm j).1 then coordinates W M i j else 0 := by
    rw [ht',ht']
    by_cases hij : (e.symm i).1 = (e.symm j).1
    · rw [if_pos hij]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : T b j = 0
      · simp [hb]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : T a i = 0
      · simp [ha]
      rw [hn,if_pos (((h.sector a i ha).trans hij).trans (h.sector b j hb).symm)]
    · rw [if_neg hij]
      apply sum_eq_zero
      intro b _
      by_cases hb : T b j = 0
      · simp [hb]
      rw [Finset.sum_mul]
      apply sum_eq_zero
      intro a _
      by_cases ha : T a i = 0
      · simp [ha]
      have bad : (e.symm a).1 ≠ (e.symm b).1 :=
        fun eq => hij (((h.sector a i ha).symm.trans eq).trans (h.sector b j hb))
      rw [hn, if_neg bad, mul_zero, zero_mul]
  change coordinates W N = _
  ext i j : 1
  rw [key,diagR]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl,diagonal_apply_eq,observed_real W hm]
  rw [diagonal_apply_ne _ hij]
  split
  · exact h.diagonal _ _ (by assumption) hij
  · rfl

omit [Nonempty ι] in
theorem pinch_blocks (e : J × K ≃ ι) (D : Frame ι) {N : Mat ι} (hm : M.PosSemidef)
    (hn : ∀ i j, coordinates D N i j =
      if (e.symm i).1 = (e.symm j).1 then coordinates D M i j else 0) :
    Pinched M N ∧ vonNeumann N = ∑ j, vonNeumann (slab e D M j) := by
  obtain ⟨V,hv,he⟩ := block_frames e D hm
  have hs := hv.resolve hm hn
  have hp : Pinched M N := ⟨V,hs⟩
  exact ⟨hp,(entropy_eq (pinched_psd hm hp).isHermitian hs).trans he⟩

end CQC.Cover.Physical
