import CQC.DiskEnclose

/-! Tail estimates for contacts close to the unit circle.
For the two integrated coefficients one can recover an extra
factor inverse in the truncation index. The estimate for W here
requires the first squared coordinate to be at least one half. -/
noncomputable section
namespace CQC.Cover.Vertical.Sharp
open Finset

variable {s t r a : ℝ} {m n : ℕ}

theorem truncate {f : ℕ → ℝ} {x : ℝ} (hf : HasSum f x)
    (hp : ∀ i, 0 ≤ f i) (hr : 0 ≤ r) (hd : r < 1)
    (hb : ∀ i, n ≤ i → f i ≤ a*r^i) :
    partialSum f n ≤ x ∧ x ≤ partialSum f n + r^n/(1-r)*a := by
  have hg := (hasSum_geometric_of_lt_one hr hd).mul_left a
  have hl := hf.summable.sum_le_tsum (range n) (fun i _ => hp i)
  rw [hf.tsum_eq] at hl
  have hu := (hg.sub hf).summable.sum_le_tsum (range n)
    (fun i hi => sub_nonneg.mpr (hb i (le_of_not_gt (fun h => hi (mem_range.mpr h)))))
  rw [(hg.sub hf).tsum_eq,sum_sub_distrib,← mul_sum] at hu
  have he : (1-r)⁻¹ - (∑ i ∈ range n, r^i) = r^n/(1-r) := by
    rw [eq_div_iff (sub_pos.mpr hd).ne',sub_mul,inv_mul_cancel₀ (sub_pos.mpr hd).ne']
    linarith only [geom_sum_mul r n]
  refine ⟨hl,?_⟩
  rw [← he,partialSum]
  linarith only [hu]

theorem convolution_le {x : ℝ} (hx : 0 ≤ x) (he : x ≤ s)
    (hr : s ≤ r) (i : ℕ) : convolution i x s ≤ ((i:ℝ)+1)*r^i := by
  have aux (j : ℕ) (hj : j ∈ range (i+1)) : x^j*s^(i-j) ≤ r^i := by
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h := mul_le_mul (pow_le_pow_left₀ hx (he.trans hr) j)
      (pow_le_pow_left₀ (hx.trans he) hr (i-j)) (pow_nonneg (hx.trans he) _)
        (pow_nonneg (hx.trans (he.trans hr)) _)
    rwa [← pow_add,Nat.add_sub_of_le hj'] at h
  simpa only [convolution,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    using sum_le_sum aux

theorem k_bound (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : s+t ≤ r) (hm : n ≤ m) :
    kTerm s t m ≤ 2/(2*(n:ℝ)+3)*r^m := by
  have hu := convolution_le ht (le_add_of_nonneg_left hs) hr m
  have hv := convolution_le hs (le_add_of_nonneg_right ht) hr m
  have hp := pow_nonneg ((add_nonneg hs ht).trans hr) m
  have hc : 0 ≤ c*t^m := mul_nonneg (by norm_num [c]) (pow_nonneg ht _)
  have hb : (convolution m t (s+t)+convolution m s (s+t))/((m:ℝ)+2) ≤ 2*r^m := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)+2)]
    linarith only [hu,hv,hp]
  rw [k_eval,kPolynomial,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right ((sub_le_self _ hc).trans hb)
    (by positivity : 0 ≤ 2*(m:ℝ)+3)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hp) (by positivity) (by gcongr))

theorem w_bound (hs : 1/2 ≤ s) (ht : 0 ≤ t) (hr : s+t ≤ r) (hd : r < 1) (hm : n ≤ m) :
    wTerm s t m ≤ 2/(2*(n:ℝ)+3)*r^m := by
  have h₀ : 0 < s := by linarith only [hs]
  have h₁ := add_nonneg h₀.le ht
  have hp := pow_nonneg (h₁.trans hr) m
  have hc : 0 ≤ c*((m:ℝ)+1)*t^m := by unfold c; positivity
  have he : s*convolution m t (s+t) ≤ r^m := by
    rw [add_comm s t,convolution_product]
    apply (sub_le_self _ (pow_nonneg ht _)).trans
    rw [add_comm t s,pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg h₁ _) (hr.trans hd.le)).trans
      (pow_le_pow_left₀ h₁ hr _)
  have hb : convolution m t (s+t) ≤ 2*r^m := by
    apply le_of_mul_le_mul_left _ h₀
    linarith only [he,mul_le_mul_of_nonneg_right hs hp]
  rw [w_eval,wPolynomial,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right ((sub_le_self _ hc).trans hb)
    (by positivity : 0 ≤ 2*(m:ℝ)+3)).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hp) (by positivity) (by gcongr))

theorem d_bound (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : s+t ≤ r) (m : ℕ) :
    termD s t m ≤ 1/2*r^m := by
  have hv := convolution_le hs (le_add_of_nonneg_right ht) hr m
  have hp := pow_nonneg ((add_nonneg hs ht).trans hr) m
  have hc : 0 ≤ c*t^m := mul_nonneg (by norm_num [c]) (pow_nonneg ht _)
  rw [termD,coefficientD,div_le_iff₀ (by positivity : 0 < 2*(m:ℝ)+3)]
  linarith only [hv,hp,hc]

end CQC.Cover.Vertical.Sharp
