import CQC.RadialCore

/-!
The six bands in the figure have a short test on the omitted
rectangles. First handle strict upper bounds. A finite union of
closed rectangles remains closed on every ray, which settles the
common edges, vertices, the diagonal and the fair-measurement axis.
-/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Concrete.Radial
open CQC.Cover.Geometry
open Set
set_option maxHeartbeats 9000000
set_option maxRecDepth 65536

noncomputable def bands : List (ℕ × ℕ) :=
  [(22641509,40000000), (19500000,60000000), (16000000,68000000),
   (15000000,78000000), (12000000,83000000), (9000000,88000000)]

noncomputable def bandTest (s : List Address) : Bool :=
  (List.finRange 1753).all fun i => (Index.mask s).testBit i.val ||
    bands.all fun p =>
      decide (p.1 ≤ (Index.entry i).region.left ∨ p.2 ≤ (Index.entry i).region.low)

theorem bounds : ∀ p ∈ bands, 0 < p.1 ∧ p.1 ≤ 23000000 ∧ 0 < p.2 ∧ p.2 ≤ 88000000 := by
  decide +kernel

theorem closed_hits (s : List Address) (x z : ℝ) :
    IsClosed {t : ℝ | hit s (t*x) (t*z)} := by
  induction s with
  | nil => simp [hit]
  | cons i s ih =>
    let b := (Index.entry i).region
    let L := Icc (Geometry.coord b.left) (Geometry.coord b.right)
    let H := Icc (Geometry.coord b.low) (Geometry.coord b.high)
    have a : IsClosed {t : ℝ | t*x ∈ L} :=
      isClosed_Icc.preimage (continuous_id.mul continuous_const)
    have c : IsClosed {t : ℝ | t*z ∈ H} :=
      isClosed_Icc.preimage (continuous_id.mul continuous_const)
    have e : {t : ℝ | hit (i::s) (t*x) (t*z)} =
        ({t : ℝ | t*x ∈ L} ∩ {t : ℝ | t*z ∈ H}) ∪ {t : ℝ | hit s (t*x) (t*z)} := by
      ext t
      simp only [hit, mem_setOf_eq, List.exists_mem_cons_iff, mem_union, mem_inter_iff, L, H, b]
    rw [e]
    exact (a.inter c).union ih

variable {s : List Address} {x z : ℝ}

theorem interior (ok : bandTest s = true) {p : ℕ × ℕ} (hp : p ∈ bands)
    (hx : 0 ≤ x) (ho : x ≤ z) (hz : 1/5 < z)
    (hl : x < Geometry.coord p.1) (hh : z < Geometry.coord p.2) : hit s x z := by
  have b := bounds p hp
  have a : x ≤ 23/100 :=
    (hl.le.trans (coord_mono b.2.1)).trans (by norm_num [Geometry.coord])
  have d : z ≤ 22/25 :=
    (hh.le.trans (coord_mono b.2.2.2)).trans (by norm_num [Geometry.coord])
  rcases locate hx ho hz (show z ≤ 1999/2000 by linarith only [d]) with ⟨i,u,v⟩ | h
  · have c := List.all_eq_true.mp ok i (List.mem_finRange i)
    rw [Bool.or_eq_true,Index.bit] at c
    refine ⟨i,c.resolve_right ?_,u,v⟩
    intro no
    have e := List.all_eq_true.mp no p hp
    rw [decide_eq_true_eq] at e
    rcases e with g|g
    · exact (not_le.mpr hl) ((coord_mono g).trans u.1)
    exact (not_le.mpr hh) ((coord_mono g).trans v.1)
  linarith only [pow_le_pow_left₀ hx a 2, pow_le_pow_left₀ (hx.trans ho) d 2,h.2]

theorem band (ok : bandTest s = true) {p : ℕ × ℕ} (hp : p ∈ bands)
    (hx : 0 ≤ x) (ho : x ≤ z)
    (hl : x ≤ Geometry.coord p.1) (hh : z ≤ Geometry.coord p.2) :
    z ≤ 1/5 ∨ hit s x z := by
  let S := {t : ℝ | t*z ≤ 1/5} ∪ {t : ℝ | hit s (t*x) (t*z)}
  have hc : IsClosed S :=
    (isClosed_le (continuous_id.mul continuous_const) continuous_const).union (closed_hits s x z)
  have hi : Ico (0:ℝ) 1 ⊆ S := by
    intro t ht
    rcases le_or_gt (t*z) (1/5) with a|a
    · exact Or.inl a
    have b := bounds p hp
    have reduce (u : ℝ) (k : ℕ) (hk : 0 < k) (hu : u ≤ Geometry.coord k) :
        t*u < Geometry.coord k := by
      have hk' : 0 < Geometry.coord k := by unfold Geometry.coord; positivity
      exact (mul_le_mul_of_nonneg_left hu ht.1).trans_lt (mul_lt_of_lt_one_left hk' ht.2)
    exact Or.inr (interior ok hp (mul_nonneg ht.1 hx)
      (mul_le_mul_of_nonneg_left ho ht.1) a (reduce _ _ b.1 hl) (reduce _ _ b.2.2.1 hh))
  have h : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  have r : (1:ℝ)*z ≤ 1/5 ∨ hit s (1*x) (1*z) := (closure_minimal hi hc) h
  simpa only [one_mul] using r

end CQC.Cover.Boxes.Recorded.Concrete.Radial
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.bounds
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.closed_hits
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.interior
#print axioms CQC.Cover.Boxes.Recorded.Concrete.Radial.band
