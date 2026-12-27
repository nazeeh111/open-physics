import CQC.TailWeightCheck

/-! The tail coefficient is at most one fifth on the entire
closed rectangle. The bound uses upper endpoints for the means
and four checks on the recorded weights. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.TailBound
open Fixed CQC.Cover.MomentBlock.Corner

theorem join_bound {t a b d : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : a ≤ d) (hb : b ≤ d) : join t a b ≤ d := by
  unfold join
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hb ht.1)).trans_eq (by ring)

theorem join_weight (x z u a b c d e f : ℝ) :
    tailWeight x z (join u a b) (join u c d) (join u e f) =
    join u (tailWeight x z a c e) (tailWeight x z b d f) := by
  unfold join tailWeight
  ring

theorem weight_mono {x z y w a b c d : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hy : x ≤ y) (hw : z ≤ w) (ha : 0 ≤ a) (hb : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    tailWeight x z a c d ≤ tailWeight y w b c d := by
  have hh : traceLimit x ≤ traceLimit y :=
    add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (by norm_num)) (by norm_num))) (pow_le_pow_left₀ hx hy 2)
  have hp : 0 ≤ traceLimit x := by unfold traceLimit; positivity
  have h := add_le_add (le_refl (1:ℝ)) hy
  have k := add_le_add (le_refl (1:ℝ)) hw
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ (1+x)*(1+z))
    (mul_le_mul h k (by positivity) (by linarith only [hy,hx])) 2
  unfold tailWeight
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by norm_num)) (by norm_num)
  exact add_le_add (add_le_add (mul_le_mul hb hh hp (ha.trans hb))
    (mul_le_mul_of_nonneg_left hq (by positivity))) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx hy 2) hd)

variable {r : Entry} {u v : ℝ}

theorem at_top (h : check r = true) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) :
    tailWeight (Geometry.coord r.region.right) (Geometry.coord r.region.high)
      (plain r u v) (r.atParam u v 2) (r.atParam u v 1) ≤ 1/5 := by
  have q := Mode.each (p := one r) h
  have he (n : ℕ) (hn : n < 4) := point (r := r) (n := n) (q n hn)
  rw [plain_eq,at_param_eq]
  dsimp only
  rw [join_weight,join_weight,join_weight]
  exact join_bound hu (join_bound hv (he 0 (by decide)) (he 1 (by decide)))
    (join_bound hv (he 2 (by decide)) (he 3 (by decide)))

theorem bound (h : check r = true) (ok : corners r = true) (hk : r.kind = .tail)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ r.x u) (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    tailWeight (r.x u) (r.z v) (r.freeAtom u v).θ
      (r.atParam u v 2) (r.atParam u v 1) ≤ 1/5 := by
  have he := base_tail ok hk hu hv
  have hn : r.kind ≠ .bounded := by rw [hk]; decide
  have hy : r.x u ≤ Geometry.coord r.region.right := by
    have d : Geometry.coord r.region.left ≤ Geometry.coord r.region.right :=
      div_le_div_of_nonneg_right (by exact_mod_cast r.dimensions.1.le) (by norm_num)
    rw [Entry.x,axis]
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr d) hu.2]
  exact (weight_mono hx hz hy (Fifth.InBand.band r hv).hi (Fifth.mixed hn hu hv)
    (mixed_le hn hu hv hz ht) he.beta he.credit).trans (at_top h hu hv)

end CQC.Cover.Boxes.Recorded.TailBound
