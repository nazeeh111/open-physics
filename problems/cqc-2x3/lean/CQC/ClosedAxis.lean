import CQC.ClosedEntry

/-! The same quantitative estimate on every edge of a verified
rectangle. At a zero smaller mean we keep the other signed mean
fixed and move into the rectangle. All entropy limits use the
original density matrix, including if it has a nontrivial kernel. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Entry
open CQC.Cover.Application CQC.Cover.Physical CQC.Cover.Physical.Limits
open CQC.Cover.Boundary CQC.Entropy Filter Topology
open scoped Matrix ComplexOrder

private theorem affine (Q : Setting) (M N : Mat AB) (t : ℝ) :
    mean (bornTable Q (blend M N t)) =
      (1-t)*mean (bornTable Q M) + t*mean (bornTable Q N) := by
  rw [born_mean,born_mean,born_mean,left_blend,blend]
  simp only [bias,Matrix.add_mul,Matrix.smul_mul,
    Matrix.trace_add,Matrix.trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]

/-- Replace the zero coordinate by w. Along the open segment only
the smaller absolute mean varies. Equality of the two at the far
endpoint is allowed. -/
theorem inward {a b w : ℝ} (ha : a = 0 ∨ b = 0) (hw : 0 < w)
    (hl : w ≤ max |a| |b|) :
    ∃ u v : ℝ, u^2+v^2 = w^2+(max |a| |b|)^2 ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        min |(1-t)*a+t*u| |(1-t)*b+t*v| = t*w ∧
        max |(1-t)*a+t*u| |(1-t)*b+t*v| = max |a| |b| := by
  rcases ha with e | e
  · subst a
    rw [abs_zero,max_eq_right (abs_nonneg b)] at hl ⊢
    refine ⟨w,b,by rw [sq_abs],?_⟩
    intro t ht ht1
    have h := (mul_le_of_le_one_left hw.le ht1).trans hl
    rw [mul_zero,zero_add,abs_of_pos (mul_pos ht hw),show (1-t)*b+t*b = b by ring]
    exact ⟨min_eq_left h,max_eq_right h⟩
  subst b
  rw [abs_zero,max_eq_left (abs_nonneg a)] at hl ⊢
  refine ⟨a,w,by rw [sq_abs,add_comm],?_⟩
  intro t ht ht1
  have h := (mul_le_of_le_one_left hw.le ht1).trans hl
  rw [mul_zero,zero_add,abs_of_pos (mul_pos ht hw),show (1-t)*a+t*a = a by ring]
  exact ⟨min_eq_right h,max_eq_left h⟩

theorem quantitative_closed {r : Entry} {Q R : Setting} {M : Mat AB}
    (atoms : AtomTests) (hv : r.Verified) (hp : paired Q R)
    (hs : State M) (h : r.Covers Q R M) :
    1/400000000 * reserve Q R M ≤ Real.log 2 * defect Q R M := by
  rcases (mean_order Q R M).1.eq_or_lt with he | hx
  · have hr : 0 < r.region.right := lt_of_le_of_lt (Nat.zero_le _) r.dimensions.1
    have hl := r.dimensions.2.1
    have hz : 0 < largeMean Q R M :=
      lt_of_lt_of_le (by unfold Geometry.coord; positivity) h.2.1
    let w := min (Geometry.coord r.region.right) (largeMean Q R M)
    have hw : 0 < w := lt_min (by unfold Geometry.coord; positivity) hz
    have hw' : w ≤ Geometry.coord r.region.right := min_le_left _ _
    have hd : w^2+(largeMean Q R M)^2 < 1 :=
      lt_of_le_of_lt (add_le_add (pow_le_pow_left₀ hw.le hw' 2)
        (pow_le_pow_left₀ hz.le h.2.2 2)) (corner_inside r)
    obtain ⟨u,v,hu,hpath⟩ := inward (Fair.either_zero he.symm) hw (min_le_right _ _)
    let N := seed (plane Q.first R.first u v)
    have hn : Interior N := seed_full (plane_hermitian _ _ _ _) (plane_trace _ _ _ _)
      (plane_square hp.1 u v) (hu.trans_lt hd)
    have hq : mean (bornTable Q N) = u := (seed_means hp u v).1
    have hr' : mean (bornTable R N) = v := (seed_means hp u v).2
    refine le_of_tendsto_of_tendsto' ((reserve_limit hs hn Q R).const_mul (1/400000000))
      ((defect_limit hs hn Q R).const_mul (Real.log 2)) ?_
    intro n
    let t := 1/((n:ℝ)+1)
    have ht : 0 < t := by unfold t; positivity
    have ht1 : t ≤ 1 := by
      unfold t
      rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
      simp
    have hm : smallMean Q R (Limits.path M N n) = t*w ∧
        largeMean Q R (Limits.path M N n) = largeMean Q R M := by
      unfold smallMean largeMean
      rw [Limits.path,affine Q,affine R,hq,hr']
      exact hpath t ht ht1
    have hc : r.Covers Q R (Limits.path M N n) := by
      rw [Covers,hm.1,hm.2]
      exact ⟨⟨(h.1.1.trans_eq he.symm).trans (mul_pos ht hw).le,
        (mul_le_of_le_one_left hw.le ht1).trans hw'⟩,h.2⟩
    have hx' := (mul_pos ht hw).trans_eq hm.1.symm
    exact regional atoms hv hc hx' Q R _ hp (Limits.interior hs hn n) rfl rfl
  exact quantitative atoms hv hp hs h hx

#print axioms inward
#print axioms quantitative_closed

end CQC.Cover.Boxes.Recorded.Entry
