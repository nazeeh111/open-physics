import Q733.ReadBase

/-! Evaluation of the physical split channels on a logical direction.
The four spin estimates remain explicit premises. -/

namespace Q733.Binary
noncomputable section
open Matrix Finset
open scoped Matrix
set_option maxRecDepth 4096
attribute [local irreducible] symbols doubles ordinary response overlapReal sideShadow
attribute [local irreducible] onSite offSite direction conjugations
set_option maxHeartbeats 480000

private def rowValue (r : ℕ → ℕ → ℂ) (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) : ℝ :=
  (r 0 3).re*u03 + (r 0 4).re*u04 + (r 0 5).re*u05 + (r 0 6).re*u06 +
  (r 1 3).re*u12 + (r 1 4).re*u13 + (r 1 5).re*u14 + (r 1 6).re*u15 + (r 1 7).re*u16

private lemma row_0 (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) :
    rowValue (fun (_ _ : ℕ) => (1:ℂ)) u03 u04 u05 u06 u12 u13 u14 u15 u16 = u03 + u04 + u05 + u06 + u12 + u13 + u14 + u15 + u16 := by
  norm_num [rowValue, restPair, mixedAxis, siteAxis, restAxis,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]

private lemma row_1 (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) :
    rowValue restAxis u03 u04 u05 u06 u12 u13 u14 u15 u16 = 6*u03 + 2*u04 - 2*u05 - 6*u06 + 10*u12 + 6*u13 + 2*u14 - 2*u15 - 6*u16 := by
  norm_num [rowValue, restPair, mixedAxis, siteAxis, restAxis,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  all_goals ring

private lemma row_2 (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) :
    rowValue siteAxis u03 u04 u05 u06 u12 u13 u14 u15 u16 = 3*u03 + 3*u04 + 3*u05 + 3*u06 - u12 - u13 - u14 - u15 - u16 := by
  norm_num [rowValue, restPair, mixedAxis, siteAxis, restAxis,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  all_goals ring

private lemma row_3 (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) :
    rowValue restPair u03 u04 u05 u06 u12 u13 u14 u15 u16 = 3*u03 - 9*u04 - 5*u05 + 15*u06 + 31*u12 + 3*u13 - 9*u14 - 5*u15 + 15*u16 := by
  norm_num [rowValue, restPair, mixedAxis, siteAxis, restAxis,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  all_goals ring

private lemma row_4 (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) :
    rowValue mixedAxis u03 u04 u05 u06 u12 u13 u14 u15 u16 = 18*u03 + 6*u04 - 6*u05 - 18*u06 - 10*u12 - 6*u13 - 2*u14 + 2*u15 + 6*u16 := by
  norm_num [rowValue, restPair, mixedAxis, siteAxis, restAxis,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  all_goals ring

private lemma row_5 (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) :
    rowValue (fun (_a w : ℕ) => (-1:ℂ)^w) u03 u04 u05 u06 u12 u13 u14 u15 u16 = -u03 + u04 - u05 + u06 - u12 + u13 - u14 + u15 - u16 := by
  norm_num [rowValue, restPair, mixedAxis, siteAxis, restAxis,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  all_goals ring

private lemma row_6 (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) :
    rowValue (fun a w => (-1:ℂ)^w*restAxis a w) u03 u04 u05 u06 u12 u13 u14 u15 u16 = -6*u03 + 2*u04 + 2*u05 - 6*u06 - 10*u12 + 6*u13 - 2*u14 - 2*u15 + 6*u16 := by
  norm_num [rowValue, restPair, mixedAxis, siteAxis, restAxis,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  all_goals ring

private lemma row_7 (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) :
    rowValue (fun a w => (-1:ℂ)^w*siteAxis a w) u03 u04 u05 u06 u12 u13 u14 u15 u16 = -3*u03 + 3*u04 - 3*u05 + 3*u06 + u12 - u13 + u14 - u15 + u16 := by
  norm_num [rowValue, restPair, mixedAxis, siteAxis, restAxis,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  all_goals ring

private lemma row_8 (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ) :
    rowValue (fun a w => (-1:ℂ)^w*mixedAxis a w) u03 u04 u05 u06 u12 u13 u14 u15 u16 = -18*u03 + 6*u04 + 6*u05 - 18*u06 + 10*u12 - 6*u13 + 2*u14 + 2*u15 - 6*u16 := by
  norm_num [rowValue, restPair, mixedAxis, siteAxis, restAxis,
    Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  all_goals ring

private lemma detected_sub {V : Frame 3} {Z : Square 3}
    (hn : trace (Zᴴ * Z) = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (S : Finset Label) (hs : ∀ p ∈ S, 1 ≤ wt p ∧ wt p ≤ 2) :
    overlapReal (direction V Z) (conjugations S (direction V Z)) = ordinary V S :=
  direction_detected (V:=V) (Z:=Z) S (fun p hp => h p (hs p hp).1 (hs p hp).2) hn

private lemma wt_off {T : Finset Label} {n : ℕ} (i : Site)
    (h : ∀ {p}, p ∈ T → wt p = n) (a : 1 ≤ n ∧ n ≤ 2) :
    ∀ p ∈ offSite i T, 1 ≤ wt p ∧ wt p ≤ 2 := by
  intro p hp
  unfold offSite at hp
  exact (h (mem_filter.mp hp).1).symm ▸ a

private lemma wt_on {T : Finset Label} {n : ℕ} (i : Site)
    (h : ∀ {p}, p ∈ T → wt p = n) (a : 1 ≤ n ∧ n ≤ 2) :
    ∀ p ∈ onSite i T, 1 ≤ wt p ∧ wt p ≤ 2 := by
  intro p hp
  unfold onSite at hp
  exact (h (mem_filter.mp hp).1).symm ▸ a


private lemma abstract_row (i : Site) (X : Op) (L : Op →ₗ[ℂ] Op)
    (r : ℕ → ℕ → ℂ)
    (low : ∀ p, wt p ≤ 2 → coeff X p = 0)
    (eig : ∀ p, L (W p) = r (cell p i) (wt p) • W p) :
    128 * overlapReal X (L X) = rowValue r (response X i 0 3) (response X i 0 4) (response X i 0 5) (response X i 0 6) (response X i 1 2) (response X i 1 3) (response X i 1 4) (response X i 1 5) (response X i 1 6) :=
  physical_response i X L r low eig

private lemma spin_row (i : Site) (X : Op) (S : Finset Label) (r : ℕ → ℕ → ℂ)
    (low : ∀ p, wt p ≤ 2 → coeff X p = 0)
    (eig : ∀ p, ∑ q ∈ S, comm q p = r (cell p i) (wt p)) :
    128 * spinValue X S = rowValue (fun a w => (-1:ℂ)^w*r a w) (response X i 0 3) (response X i 0 4) (response X i 0 5) (response X i 0 6) (response X i 1 2) (response X i 1 3) (response X i 1 4) (response X i 1 5) (response X i 1 6) := by
  have h := abstract_row i X ((conjugations S).comp spinMap)
    (fun a w => (-1:ℂ)^w*r a w) low
    (spin_axis (i:=i) (r:=r) (lift_character i S r eig))
  simp only [LinearMap.comp_apply] at h
  exact h

private lemma plain_row (i : Site) (X : Op) (S : Finset Label) (r : ℕ → ℕ → ℂ)
    (low : ∀ p, wt p ≤ 2 → coeff X p = 0)
    (eig : ∀ p, ∑ q ∈ S, comm q p = r (cell p i) (wt p))
    {a : ℝ} (h : overlapReal X (conjugations S X) = a) :
    128 * a = rowValue r (response X i 0 3) (response X i 0 4) (response X i 0 5) (response X i 0 6) (response X i 1 2) (response X i 1 3) (response X i 1 4) (response X i 1 5) (response X i 1 6) :=
  (congrArg (fun c : ℝ => 128*c) h.symm).trans
    (abstract_row i X (conjugations S) r low (lift_character i S r eig))

private lemma self_row (i : Site) (X : Op)
    (low : ∀ p, wt p ≤ 2 → coeff X p = 0) (h : overlapReal X X = 1) :
    128 = rowValue (fun _ _ => 1) (response X i 0 3) (response X i 0 4) (response X i 0 5) (response X i 0 6) (response X i 1 2) (response X i 1 3) (response X i 1 4) (response X i 1 5) (response X i 1 6) := by
  have p := abstract_row i X LinearMap.id (fun _ _ => 1) low
    (fun _ => by rw [LinearMap.id_apply,one_smul])
  simpa only [LinearMap.id_apply,h,mul_one] using p

private lemma reduction (f h b g p t v x y z l : ℝ)
    (u03 u04 u05 u06 u12 u13 u14 u15 u16 : ℝ)
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (mass : 5*(f+h)+b+g+4*(p+t+v) ≤ 1)
    (xl : -3*p ≤ 2*x) (xh : 2*x ≤ p)
    (yl : -3*t ≤ 2*y) (yh : y ≤ 2*t)
    (zl : -3*v ≤ 2*z) (zh : z ≤ 2*v)
    (ll : 22/100 ≤ 3+f+b-2*t+l)
    (lh : 51/100 ≤ 2-f+2*h-g-2*t-3*p-3*v-l)
    (t0 : 128 = rowValue (fun (_ _ : ℕ) => (1:ℂ)) u03 u04 u05 u06 u12 u13 u14 u15 u16)
    (t1 : 128*f = rowValue restAxis u03 u04 u05 u06 u12 u13 u14 u15 u16)
    (t2 : 128*h = rowValue siteAxis u03 u04 u05 u06 u12 u13 u14 u15 u16)
    (t3 : 128*b = rowValue restPair u03 u04 u05 u06 u12 u13 u14 u15 u16)
    (t4 : 128*g = rowValue mixedAxis u03 u04 u05 u06 u12 u13 u14 u15 u16)
    (t5 : 128*x = rowValue (fun (_a w : ℕ) => (-1:ℂ)^w) u03 u04 u05 u06 u12 u13 u14 u15 u16)
    (t6 : 128*y = rowValue (fun a w => (-1:ℂ)^w*restAxis a w) u03 u04 u05 u06 u12 u13 u14 u15 u16)
    (t7 : 128*z = rowValue (fun a w => (-1:ℂ)^w*siteAxis a w) u03 u04 u05 u06 u12 u13 u14 u15 u16)
    (t8 : 128*l = rowValue (fun a w => (-1:ℂ)^w*mixedAxis a w) u03 u04 u05 u06 u12 u13 u14 u15 u16) :
    52/100 ≤ u03 ∧ 194/100 ≤ u04 ∧ 44/100 ≤ u05 ∧
    102/100 ≤ u06 ∧ 44/100 ≤ u12 ∧ 602/100 ≤ u13 ∧
    1702/100 ≤ u14 ∧ 1694/100 ≤ u15 ∧ 1650/100 ≤ u16 := by
  exact Q733.Tomography.nine_bounds f h b g p t v x y z l
    u03 u04 u05 u06 u12 u13 u14 u15 u16
    hf hh hb hg hp ht hv mass xl xh yl yh zl zh ll lh
    (t0.trans (row_0 u03 u04 u05 u06 u12 u13 u14 u15 u16))
    (t1.trans (row_1 u03 u04 u05 u06 u12 u13 u14 u15 u16))
    (t2.trans (row_2 u03 u04 u05 u06 u12 u13 u14 u15 u16))
    (t3.trans (row_3 u03 u04 u05 u06 u12 u13 u14 u15 u16))
    (t4.trans (row_4 u03 u04 u05 u06 u12 u13 u14 u15 u16))
    (t5.trans (row_5 u03 u04 u05 u06 u12 u13 u14 u15 u16))
    (t6.trans (row_6 u03 u04 u05 u06 u12 u13 u14 u15 u16))
    (t7.trans (row_7 u03 u04 u05 u06 u12 u13 u14 u15 u16))
    (t8.trans (row_8 u03 u04 u05 u06 u12 u13 u14 u15 u16))

set_option maxHeartbeats 950000 in
theorem nine_physical {V : Frame 3} {Z : Square 3} (i : Site) (hv : Vᴴ * V = 1)
    (h : ∀ p, 1 ≤ wt p → wt p ≤ 2 → detected V p)
    (hz : trace Z = 0) (hn : trace (Zᴴ * Z) = 1)
    (hs : spinEstimates V i (direction V Z)) :
    let U := response (direction V Z) i
    52/100 ≤ U 0 3 ∧ 194/100 ≤ U 0 4 ∧ 44/100 ≤ U 0 5 ∧
    102/100 ≤ U 0 6 ∧ 44/100 ≤ U 1 2 ∧ 602/100 ≤ U 1 3 ∧
    1702/100 ≤ U 1 4 ∧ 1694/100 ≤ U 1 5 ∧ 1650/100 ≤ U 1 6 := by
  dsimp only
  obtain ⟨xl,xh,yl,yh,zl,zh,ll,lh⟩ := hs
  let X := direction V Z
  have low := direction_low hv h hz
  have v0 : overlapReal X X = 1 := direction_self hv hn
  have v1 := detected_sub hn h _ (wt_off i symbols_wt (by decide))
  have v2 := detected_sub hn h _ (wt_on i symbols_wt (by decide))
  have v3 := detected_sub hn h _ (wt_off i doubles_wt (by decide))
  have v4 := detected_sub hn h _ (wt_on i doubles_wt (by decide))
  exact reduction
    (ordinary V (offSite i symbols)) (ordinary V (onSite i symbols))
    (ordinary V (offSite i doubles)) (ordinary V (onSite i doubles))
    (mean V (spinMap (proj V))/3)
    (sideShadow V (offSite i symbols)) (sideShadow V (onSite i symbols))
    (overlapReal X (spinMap X)) (spinValue X (offSite i symbols))
    (spinValue X (onSite i symbols)) (spinValue X (onSite i doubles))
    (response X i 0 3) (response X i 0 4) (response X i 0 5) (response X i 0 6)
    (response X i 1 2) (response X i 1 3) (response X i 1 4)
    (response X i 1 5) (response X i 1 6) (ordinary_nonnegative V (offSite i symbols)) (ordinary_nonnegative V (onSite i symbols))
    (ordinary_nonnegative V (offSite i doubles)) (ordinary_nonnegative V (onSite i doubles))
    (div_nonneg (shadow_id V) (by norm_num : (0:ℝ) ≤ 3))
    (sideShadow_nonnegative V (offSite i symbols)) (sideShadow_nonnegative V (onSite i symbols))
    (split_simplex i hv h) xl xh yl yh zl zh ll lh
    (self_row i X low v0)
    (plain_row i X (offSite i symbols) restAxis low (char_off i) v1)
    (plain_row i X (onSite i symbols) siteAxis low (char_on i) v2)
    (plain_row i X (offSite i doubles) restPair low (char_rest i) v3)
    (plain_row i X (onSite i doubles) mixedAxis low (char_mixed i) v4)
    (abstract_row i X spinMap (fun _ w => (-1:ℂ)^w) low reflect_W)
    (spin_row i X (offSite i symbols) restAxis low (char_off i))
    (spin_row i X (onSite i symbols) siteAxis low (char_on i))
    (spin_row i X (onSite i doubles) mixedAxis low (char_mixed i))

end
end Q733.Binary
