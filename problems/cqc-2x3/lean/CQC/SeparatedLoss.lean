import CQC.SeparatedOrder

/-! Numerical consequences of the metric and leakage inequalities.
The variables in these lemmas are real numbers. The hypotheses
involving measured information are proved in the paper. -/
noncomputable section
namespace CQC.Separated

def cutoff : ℝ := 1-7/100000

theorem separate_ratio {s t : ℝ} (ht : 0 < t) (h : 7*t ≤ 3*s) :
    2/5 ≤ (s-t)/(s+t) ∧ (s-t)/(s+t) < 1 := by
  have hst : 0 < s+t := by linarith
  constructor
  · apply (le_div_iff₀ hst).mpr
    linarith
  · apply (div_lt_iff₀ hst).mpr
    linarith

theorem rare {t u p l : ℝ} (ht : 0 < t) (lp : t*(1-l) ≤ p)
    (up : u ≤ p) (small : p ≤ t/1000000) :
    1000000*u ≤ t ∧ 999/1000 < l := by
  constructor
  · linarith
  · apply lt_of_mul_lt_mul_left _ ht.le
    linarith

theorem compression_floor {w B T V L G₀ G D : ℝ}
    (hT : 0 ≤ T) (wh : w ≤ 1) (hB : 0 ≤ B)
    (hl : 3/4*(1-w)*B ≤ L)
    (hg : G₀ ≤ V-L-w^2/3*T)
    (hv : V-L = (1-w^2)*B+w^2*T)
    (hd : D ≤ V/300000) (hu : G ≤ G₀+10/69*L+D) :
    G ≤ 781/1000*V := by
  have hl' := mul_nonneg (sub_nonneg.mpr wh) hB
  have hm := mul_nonneg (sq_nonneg w) hT
  have hq := mul_nonneg (sq_nonneg (1-w)) hB
  linarith only [hB,hl,hl',hm,hq,hg,hv,hd,hu]

theorem frame_cap {e : ℝ} (h : 842/1000 < 1001/1000 - (1-10/69)*e) :
    e < cap := by
  unfold cap
  linarith

theorem pick_order {g a b : ℝ} (hg : g ≤ 1+578/1000)
    (h : cutoff < (1-k)*a + k*g) (h' : cutoff < (1-k)*b + k*g) :
    842/1000 < a ∧ 842/1000 < b := by
  unfold cutoff k at h h'
  constructor <;> linarith

theorem plane_to_metric {G G₀ V L : ℝ} (hv : 0 ≤ V) (hl : 0 ≤ L)
    (hp : G₀ ≤ floorVal*(V-(1-credit)*L))
    (hd : G ≤ G₀+(1+k)*(V/10000+(10/69+25/10000)*L)) :
    G ≤ (cutoff-1/125000)*V := by
  unfold cutoff
  unfold floorVal credit at hp
  unfold k at hd
  linarith

theorem to_gap {g dx dz vx vz mx mz : ℝ}
    (hx : dx - mx ≤ 2*g) (hz : dz - mz ≤ 2*g) (vx' : vx ≤ dx) (vz' : vz ≤ dz)
    (h : mx ≤ cutoff*dx ∨ mz ≤ cutoff*dz) :
    7/200000*min vx vz ≤ g := by
  unfold cutoff at h
  rcases h with h|h
  · linarith only [hx,h,vx',min_le_left vx vz]
  · linarith only [hz,h,vz',min_le_right vx vz]

theorem trace_threshold {S detS detL g : ℝ} (gl : 1 ≤ g)
    (gh : g ≤ 15774/10000)
    (hs : g*(S-g) ≤ detS) (hl : -detS ≤ detL)
    (h : 1-(1+k)/2*S+((1+k)/2)^2*detS+((1-k)/2)^2*detL < 0) :
    1735/1000 < S := by
  have hd : 0 < (1+k)/2-k*g := by unfold k; linarith
  have hh := mul_nonneg (sub_nonneg.mpr gh)
    (show 0 ≤ 15774/10000 + g - 1735/1000 from by linarith)
  by_contra! he
  have hv := mul_nonneg hd.le (sub_nonneg.mpr he)
  unfold k at hv h
  linarith only [hs,hl,h,hv,hh]

end CQC.Separated
