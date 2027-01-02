import Envelope

/-!
# A scalar interval estimate

A positive interval of length d after t initial coordinates contributes
at most d (S / (d+t) - (S-t) / k). We prove the required grid bound
by positive products, without invoking a continuous convexity theorem.
-/

noncomputable section
namespace Alignment

def interval (K S d t : ℝ) : ℝ := d*(S/(d+t)-(S-t)/K)

variable {K S d t r : ℝ}

theorem scaled_gap {x y c v : ℝ} (hc : 0 < c) (hv : 0 ≤ v) (h : c*(y-x) = v) :
    x ≤ y := by
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hv.trans h.ge) hc)

theorem interval_parabola (hk : 0 < K) (hd : 0 < d) (ht : 0 ≤ t)
    (hS : S ≤ d+t) (hb : d+t ≤ K) :
    interval K S d t ≤ d*(1-d/K) := by
  have hp := add_pos_of_pos_of_nonneg hd ht
  have h := mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hb))
  refine scaled_gap (mul_pos hk hp) h ?_
  unfold interval
  field_simp
  ring

theorem interval_flat (hk : 0 < K) (hd : 0 < d) (ht : 0 ≤ t)
    (h : d*(d+t) ≤ K*S) :
    interval K S d t ≤ S*(1-d/K) := by
  have hp := add_pos_of_pos_of_nonneg hd ht
  have a := mul_nonneg ht (sub_nonneg.mpr h)
  refine scaled_gap (mul_pos hk hp) a ?_
  unfold interval
  field_simp
  ring

theorem interval_push (hk : 0 < K) (hd : 0 < d) (ht : 0 ≤ t)
    (hr : t ≤ r) (h : K*S ≤ d*(d+t)) :
    interval K S d t ≤ interval K S d r := by
  have hp := add_pos_of_pos_of_nonneg hd ht
  have hq := add_pos_of_pos_of_nonneg hd (ht.trans hr)
  have a : K*S ≤ (d+t)*(d+r) := by
    rw [mul_comm (d+t)]
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (ht.trans hr)) hp.le)
  have b := mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr a))
  refine scaled_gap (mul_pos (mul_pos hk hp) hq) b ?_
  unfold interval
  field_simp
  ring

theorem interval_low (hk : 0 < K) (hd : 0 < d) (hr : 0 ≤ r)
    (hb : d+r ≤ K) (h : d*S ≤ r*(d+r)) :
    interval K S d r ≤ r*(1-r/K) := by
  have hp := add_pos_of_pos_of_nonneg hd hr
  have a := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)
  refine scaled_gap (mul_pos hk hp) a ?_
  unfold interval
  field_simp
  ring

theorem interval_high (hk : 0 < K) (hd : 0 < d) (hr : 1 ≤ r)
    (ha : r+1 ≤ d) (hb : d+r+1 ≤ K) (h : r*(d+r) ≤ d*S) :
    interval K S d r ≤ S*(1-(r+1)/K) := by
  have hr0 : 0 ≤ r := by linarith only [hr]
  have hp := add_pos_of_pos_of_nonneg hd hr0
  have a : d ≤ r*(K-r-1) :=
    le_trans (by linarith only [hb] : d ≤ K-r-1)
      (le_mul_of_one_le_left (by linarith only [hd,hb]) hr)
  have b := mul_nonneg (mul_nonneg hr0 hp.le) (sub_nonneg.mpr a)
  have c : 0 ≤ r*K+(d-r-1)*(d+r) :=
    add_nonneg (mul_nonneg hr0 hk.le) (mul_nonneg (by linarith only [ha]) hp.le)
  have e := mul_nonneg c (sub_nonneg.mpr h)
  refine scaled_gap (mul_pos hd (mul_pos hk hp)) (add_nonneg b e) ?_
  unfold interval
  field_simp
  ring

theorem interval_grid {k d t : ℕ} (hk : 0 < k) (hd : 0 < d)
    (ht : (t:ℝ) ≤ S) (hS : S ≤ (d:ℝ)+t) (hb : d+t ≤ k) :
    interval k S d t ≤ E k S := by
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have D : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have T : (0:ℝ) ≤ t := Nat.cast_nonneg _
  have S0 := T.trans ht
  have dk : d ≤ k := by omega
  have U := interval_parabola K D T hS (by exact_mod_cast hb)
  by_cases a : (d:ℝ) ≤ S
  · refine U.trans ?_
    simpa [gain, min_eq_left a, factor] using gain_le S dk
  by_cases b : ((k-d:ℕ):ℝ) ≤ S
  · refine U.trans ?_
    have g := gain_le S (show k-d ≤ k by omega)
    rw [gain, min_eq_left b, quadratic_flip hk dk] at g
    exact g
  let r := ⌊S⌋₊
  have ra : (r:ℝ) ≤ S := Nat.floor_le S0
  have rb : S ≤ ((r+1:ℕ):ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one S).le
  have rt : t ≤ r := Nat.le_floor ht
  have rd : r+1 ≤ d := Nat.succ_le_of_lt (by
    exact_mod_cast (lt_of_le_of_lt ra (lt_of_not_ge a)))
  have rk : d+r+1 ≤ k := by
    have m : r < k-d := by exact_mod_cast (lt_of_le_of_lt ra (lt_of_not_ge b))
    omega
  have nextBound : S * factor k (r+1) ≤ E k S := by
    simpa only [gain,min_eq_right rb] using gain_le S (by omega : r+1 ≤ k)
  have flat : S * factor k d ≤ E k S :=
    (mul_le_mul_of_nonneg_left (factor_anti k rd) S0).trans nextBound
  rcases le_total ((d:ℝ)*(d+t)) ((k:ℝ)*S) with f|f
  · exact (interval_flat K D T f).trans flat
  have rise := interval_push K D T (by exact_mod_cast rt : (t:ℝ) ≤ r) f
  by_cases zr : r = 0
  · rw [zr] at rise
    refine rise.trans ?_
    have e : interval k S d 0 = S * factor k d := by
      unfold interval factor
      field_simp
      ring
    rw [Nat.cast_zero,e]
    exact flat
  rcases le_total ((d:ℝ)*S) ((r:ℝ)*(d+r)) with l|l
  · have v := interval_low K D (Nat.cast_nonneg r)
      (by exact_mod_cast (show d+r ≤ k by omega)) l
    refine rise.trans (v.trans ?_)
    simpa [gain,min_eq_left ra,factor] using gain_le S (by omega : r ≤ k)
  · have v := interval_high K D (by exact_mod_cast (show 1 ≤ r by omega))
      (by exact_mod_cast rd) (by exact_mod_cast rk) l
    refine rise.trans (v.trans ?_)
    simpa [factor] using nextBound

end Alignment
