import TwoSites

/-!
# Selecting saturated counts

A necessary condition eliminates counts before exact sign bisection.
The integer m need only run from 1 to floor(k/2) by all_saturated_pairs.
-/

noncomputable section
namespace ExactPair
open Finset Real

variable {L x u a b ω t : ℝ} {m n k q : ℕ}

def midShare (q : ℕ) : ℝ := 1/(2*(q:ℝ))
def axis (q : ℕ) (ω : ℝ) := leading (midShare q) ω
def curvature (q : ℕ) (ω : ℝ) := axis q ω-1/2
def predicted (q : ℕ) (ω : ℝ) := 1/(2*curvature q ω)
def allowance (q : ℕ) (ω : ℝ) :=
  axis q ω/(4*(q:ℝ)-1) + 3*(axis q ω)^2/(8*(q:ℝ)^2)
def grid (k m : ℕ) := 1-2*(m:ℝ)/k
def quadratic (a t : ℝ) := a+t-(a-1/2)*t^2
def normalizedLog (k q m : ℕ) := 4*log (pairCost k q m)/k

theorem midpoint_bounds (hq : 1≤q) : 0<midShare q ∧ midShare q≤1/2 := by
  have h : (1:ℝ)≤q := by exact_mod_cast hq
  unfold midShare
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [h])⟩

theorem axis_formula (_hq : 1≤q) (hω : Omega ω) :
    axis q ω = log (4*(q:ℝ)/ω) := by
  have hw := hω.1
  rw [axis,leading,midShare]
  congr 1
  field_simp
  ring

theorem axis_lower (hq : 1≤q) (hω : Omega ω) : 1 ≤ axis q ω := by
  have hh := midpoint_bounds hq
  have hw := hω.1
  have he : 4≤2/(ω*midShare q) := by
    rw [le_div_iff₀ (by have hm := hh.1;positivity)]
    linarith only [mul_le_mul (omega_small hω).le hh.2 hh.1.le (by norm_num)]
  have hg := log_le_log (by norm_num) he
  rw [show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat] at hg
  unfold axis leading
  linarith only [hg,log2_lo]

theorem grid_bounds (hk : 2≤k) (hm : m∈Icc 1 (k/2)) :
    0≤grid k m ∧ grid k m<1 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  have ht : 2*(m:ℝ) ≤ k := by exact_mod_cast (show 2*m≤k by omega)
  have hu : (0:ℝ)<k := by positivity
  unfold grid
  exact ⟨sub_nonneg.mpr ((div_le_one hu).mpr ht),sub_lt_self _ (by positivity)⟩

theorem scaled_share (hk : 2≤k) (hq : 1≤q) (hm : m∈Icc 1 (k/2)) :
    frac m (k*q-m) = midShare q * (1-grid k m) := by
  have he := mem_Icc.mp hm
  have hd := Nat.le_mul_of_pos_right k hq
  rw [frac,←Nat.cast_add,Nat.add_sub_of_le (show m≤k*q by omega),Nat.cast_mul,
    grid,sub_sub_cancel,midShare]
  field_simp
  ring

theorem scale_identity (hk : 2≤k) (hq : 1≤q) (hm : m∈Icc 1 (k/2)) :
    normalizedLog k q m = (1-(grid k m)^2)*(-log (tuned m (k*q-m)^(m+(k*q-m)))) := by
  have h := small_tuned hk hq hm
  have he := mem_Icc.mp hm
  have hd := Nat.le_mul_of_pos_right k hq
  have ht : m+(k*q-m)=k*q := by omega
  rw [normalizedLog,pairCost,←loss_full ht (by omega) hq,
    log_cost h,full_ratio ht (by omega) hq (by omega),grid,
    Nat.cast_mul,Nat.cast_sub (show m≤k by omega)]
  field_simp
  ring

theorem shift_identity (hu : 0<u) (ht : t<1) (hω : Omega ω) :
    leading (u*(1-t)) ω = leading u ω - log (1-t) := by
  have hw := hω.1
  have hv := sub_pos.mpr ht
  rw [leading,leading,←mul_assoc,div_mul_eq_div_div,log_div (by positivity) hv.ne']

theorem weighted_shift (hu : 0<u) (h0 : 0≤t) (ht : t<1) (ha : 1≤a) :
    u*(1-t)*(a-log (1-t)) ≤ u*a := by
  linarith only [mul_le_mul_of_nonneg_left (entropy_lower (sub_pos.mpr ht)) hu.le,
    mul_le_mul_of_nonneg_left ha (mul_nonneg hu.le h0)]

theorem allowance_formula (hq : 1≤q) (ω : ℝ) :
    allowance q ω = (midShare q * axis q ω)/(2-midShare q) +
      3/2*(midShare q * axis q ω)^2 := by
  have hh : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp := (midpoint_bounds hq).1
  have hn := (midpoint_bounds hq).2
  have h0 : 0<4*(q:ℝ)-1 := by linarith only [hh]
  have h1 : 0<2-midShare q := by linarith only [hn]
  have he : axis q ω/(4*(q:ℝ)-1) = (midShare q * axis q ω)/(2-midShare q) := by
    rw [div_eq_div_iff h0.ne' h1.ne',midShare]
    field_simp
    ring_nf
    simp
  rw [allowance,he,midShare]
  congr 1
  field_simp
  ring_nf
  simp

theorem upper_shift (h : 0<x) (hh : x≤u) (hu : u≤1/2)
    (ha : 1≤a) (hb' : 0<b) (hb : x*b ≤ u*a) :
    (2*b-x)/(2-x) + 3/2*(x*b)^2 ≤ b+(u*a)/(2-u)+3/2*(u*a)^2 := by
  have h0 : 0<2-x := by linarith only [hh,hu]
  have h1 : 0<2-u := by linarith only [hu]
  have h2 := h.trans_le hh
  have hp : 0≤u*a := by positivity
  have he : (2*b-x)/(2-x) = b+(x*b-x)/(2-x) := by
    field_simp
    ring
  rw [he]
  have hd := div_le_div₀ hp (show x*b-x ≤ u*a by linarith only [h,hb]) h1
    (show 2-u ≤ 2-x by linarith only [hh])
  have hs := pow_le_pow_left₀ (show 0≤x*b by positivity) hb 2
  linarith only [hd,hs]

theorem grid_scale_bounds (hk : 2≤k) (hq : 1≤q) (hm : m∈Icc 1 (k/2)) (hω : Omega ω) :
    let L := -log (tuned m (k*q-m)^(m+(k*q-m)))
    let t := grid k m
    axis q ω-log (1-t) < L ∧ L ≤ axis q ω-log (1-t)+allowance q ω := by
  have h := small_tuned hk hq hm
  have h1 := mem_Icc.mp hm
  have hd := Nat.le_mul_of_pos_right k hq
  have hs : m≤k*q-m := by omega
  have hh := logarithmic_window h hs hω
  have he := scaled_share hk hq hm
  have hu := midpoint_bounds hq
  have ht := grid_bounds hk hm
  have hf := frac_mem h.hr h.hs
  have hb := axis_lower hq hω
  have hx : frac m (k*q-m) ≤ midShare q := by
    rw [he]
    exact mul_le_of_le_one_right hu.1.le (sub_le_self _ ht.1)
  have ha : leading (frac m (k*q-m)) ω = axis q ω-log (1-grid k m) := by
    rw [he,shift_identity hu.1 ht.2 hω,axis]
  have hv : 1 ≤ leading (frac m (k*q-m)) ω := by
    rw [ha]
    linarith only [hb,log_nonpos (sub_nonneg.mpr ht.2.le) (sub_le_self _ ht.1)]
  have hw : frac m (k*q-m)*leading (frac m (k*q-m)) ω ≤ midShare q*axis q ω := by
    rw [ha,he]
    exact weighted_shift hu.1 ht.1 ht.2 hb
  dsimp only
  rw [←ha,allowance_formula hq]
  constructor
  · refine lt_of_le_of_lt ?_ hh.1
    rw [corrected,le_div_iff₀ (by linarith only [hf.2])]
    linarith only [mul_le_mul_of_nonneg_left hv hf.1.le]
  rw [←add_assoc]
  exact hh.2.trans (upper_shift hf.1 hx hu.2 hb (zero_lt_one.trans_le hv) hw)

theorem parabolic_enclosure {η : ℝ} (h0 : 0≤t) (ht : t<1) (he : 0≤η)
    (hl : a-log (1-t)<L) (hu : L≤a-log (1-t)+η) :
    quadratic a t-3/2*t^3 < (1-t^2)*L ∧
      (1-t^2)*L ≤ quadratic a t-1/2*t^3+η := by
  have hp : 0<1-t^2 := by nlinarith only [h0,ht]
  have hn := sub_pos.mpr ht
  unfold quadratic
  constructor
  · have hh := mul_lt_mul_of_pos_left hl hp
    have hg := mul_le_mul_of_nonneg_left (log_sub_lower h0 ht) hp.le
    linarith only [hh,hg,mul_nonneg hn.le (show 0≤t^3 by positivity)]
  have hh := mul_le_mul_of_nonneg_left hu hp.le
  have hg := mul_le_mul_of_nonneg_left (log_sub_upper h0 ht) hp.le
  have e : (1-t^2)*(t+t^2/(2*(1-t))) = t+t^2/2-t^3/2 := by
    field_simp
    ring
  rw [e] at hg
  linarith only [hh,hg,mul_nonneg (sq_nonneg t) he]

theorem grid_enclosure (hk : 2≤k) (hq : 1≤q) (hm : m∈Icc 1 (k/2)) (hω : Omega ω) :
    let t := grid k m
    let Q := quadratic (axis q ω) t
    Q-3/2*t^3 < normalizedLog k q m ∧
      normalizedLog k q m ≤ Q-1/2*t^3+allowance q ω := by
  have hh := grid_bounds hk hm
  have ha := grid_scale_bounds hk hq hm hω
  have h1 := axis_lower hq hω
  have hd : (1:ℝ)≤q := by exact_mod_cast hq
  have hp : 0<4*(q:ℝ)-1 := by linarith only [hd]
  have he : 0≤allowance q ω := by unfold allowance;positivity
  dsimp only
  rw [scale_identity hk hq hm]
  exact parabolic_enclosure hh.1 hh.2 he ha.1 ha.2

theorem square_gap (hq : 1≤q) (hω : Omega ω) (x y : ℝ) :
    curvature q ω*((x-predicted q ω)^2 - (y-predicted q ω)^2) =
      quadratic (axis q ω) y - quadratic (axis q ω) x := by
  have h1 : 0 < curvature q ω := by
    unfold curvature
    linarith only [axis_lower hq hω]
  unfold predicted
  field_simp
  unfold curvature quadratic
  ring

/-- A comparison with any candidate n gives a necessary condition for m.
In particular one may choose n nearest the predicted point. -/
theorem selection (hk : 2≤k) (hq : 1≤q) (hm : m∈Icc 1 (k/2)) (hn : n∈Icc 1 (k/2))
    (hω : Omega ω) (hc : pairCost k q n ≤ pairCost k q m) :
    curvature q ω*((grid k m-predicted q ω)^2 - (grid k n-predicted q ω)^2) <
      3/2*(grid k n)^3 + allowance q ω := by
  have he : normalizedLog k q n ≤ normalizedLog k q m :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le
        (pairCost_one hk hq hn)) hc) (by norm_num)) (by positivity)
  have hh := (grid_enclosure hk hq hm hω).2
  have hl := (grid_enclosure hk hq hn hω).1
  have hp := (grid_bounds hk hm).1
  rw [square_gap hq hω]
  linarith only [hh,hl,he,show 0≤(grid k m)^3 by positivity]

theorem select_maximizer (hk : 2≤k) (hq : 1≤q) (hω : Omega ω) :
    ∃ m∈Icc 1 (k/2), pairCost k q m = twoSiteCost k q hk ∧
      ∀ n∈Icc 1 (k/2),
      curvature q ω*((grid k m-predicted q ω)^2 - (grid k n-predicted q ω)^2) <
        3/2*(grid k n)^3 + allowance q ω := by
  have hn : (Icc 1 (k/2)).Nonempty := ⟨1,mem_Icc.mpr (by omega)⟩
  obtain ⟨m,hm,e⟩ := exists_mem_eq_sup' hn (pairCost k q)
  refine ⟨m,hm,e.symm,?_⟩
  intro n hh
  apply selection hk hq hm hh hω
  rw [←e]
  exact le_sup' (pairCost k q) hh

end ExactPair
end
