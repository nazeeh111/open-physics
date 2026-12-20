import CQC.RotationSharp

/-!
Average and difference coordinates for the band. Mixing the
two certificates preserves the corner reserve. The shifts in
the two comparisons have to agree within a mixture.
-/

noncomputable section
namespace CQC.Rotation
open Finset

def mix (p x y : ℝ) : ℝ := (1-p)*x+p*y

theorem mix_nonneg {p x y : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ mix p x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hx) (mul_nonneg hp hy)

theorem mix_lower {p x y a : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (hx : a ≤ x) (hy : a ≤ y) : a ≤ mix p x y := by
  have h := mix_nonneg hp hu (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  unfold mix at *
  linarith

theorem combine_comparisons {p a b r s c d u v e f : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : 0 ≤ a+r) (hb : 0 ≤ b+s)
    (hc : mix p a b + e ≤ c) (hd : mix p r s + f ≤ d)
    (h : c+d ≤ u+v) : e+f ≤ u+v := by
  have z := mix_nonneg hp hu ha hb
  unfold mix at *
  linarith

theorem band_parameters {x z : ℝ} (ho : z ≤ x)
    (hd : |x-z| ≤ 5/1000) (hl : 400/1000 ≤ (x+z)/2)
    (hu : (x+z)/2 ≤ 455/1000) :
    3975/10000 ≤ z ∧ x ≤ 4575/10000 ∧
    0 ≤ (x-z)/2 ∧ (x-z)/2 ≤ 1/400 := by
  have j := (abs_le.mp hd).2
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem band_distance {u v a b c d : ℝ}
    (hu : a ≤ u) (hv : v ≤ b)
    (hm : b-a ≤ 4/1000) (hc : 0 ≤ c) (hd : d ≤ 1/400) :
    v+d ≤ u+c+65/10000 := by linarith

def segment (m : ℝ) (a b : ℕ) : Prop :=
  a ≤ m ∧ m ≤ b

def mesh : List (ℕ × ℕ) :=
  [(400, 402), (402, 404), (404, 408), (408, 412),
   (412, 415), (415, 418), (418, 421), (421, 424),
   (424, 427), (427, 429), (429, 431), (431, 433), (433, 435),
   (435, 439), (439, 443), (443, 447), (447, 451),
   (451, 455)]

theorem mesh_width (p : ℕ × ℕ) (h : p ∈ mesh) :
    p.1 < p.2 ∧ p.2 ≤ p.1+4 := by
  simp only [mesh, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem mesh_cover {m : ℝ} (lo : 400 ≤ m) (hi : m ≤ 455) :
    ∃ p ∈ mesh, segment m p.1 p.2 := by
  by_cases h0 : m ≤ 402
  · exact ⟨(400,402), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h1 : m ≤ 404
  · exact ⟨(402,404), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h2 : m ≤ 408
  · exact ⟨(404,408), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h3 : m ≤ 412
  · exact ⟨(408,412), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h4 : m ≤ 415
  · exact ⟨(412,415), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h5 : m ≤ 418
  · exact ⟨(415,418), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h6 : m ≤ 421
  · exact ⟨(418,421), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h7 : m ≤ 424
  · exact ⟨(421,424), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h8 : m ≤ 427
  · exact ⟨(424,427), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h9 : m ≤ 429
  · exact ⟨(427,429), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h10 : m ≤ 431
  · exact ⟨(429,431), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h11 : m ≤ 433
  · exact ⟨(431,433), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h12 : m ≤ 435
  · exact ⟨(433,435), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h13 : m ≤ 439
  · exact ⟨(435,439), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h14 : m ≤ 443
  · exact ⟨(439,443), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h15 : m ≤ 447
  · exact ⟨(443,447), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  by_cases h16 : m ≤ 451
  · exact ⟨(447,451), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩
  exact ⟨(451,455), by decide, by unfold segment; constructor <;> norm_num <;> linarith⟩

theorem band_corner_ratio {x b : ℝ}
    (h : 0 ≤ x) (hb : b ≤ x+65/10000) (hl : 0 ≤ b) (hu : x ≤ 4575/10000) :
    99/100*(1-x^2) ≤ 1-b^2 := by
  have a : b^2 ≤ (x+65/10000)^2 := by nlinarith
  have d : x^2 ≤ (4575/10000:ℝ)^2 := by nlinarith
  linarith

theorem band_cos {c w a x : ℝ}
    (ha : a ≤ 92/100) (hx : 3975/10000 ≤ x)
    (hw : 1/5 ≤ w) (hu : w ≤ 3/10)
    (hc : c*(1+w^2) = a*(1-w^2)-x*(2*w)) :
    c ≤ 7/10 := by
  have a1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1-w^2 by nlinarith)
  have x1 := mul_le_mul_of_nonneg_right hx (show 0 ≤ 2*w by linarith)
  have t : (1/5:ℝ)^2 ≤ w^2 := by nlinarith
  have b : c*(1+w^2) ≤ 7/10*(1+w^2) := by linarith
  by_contra! h
  exact (not_lt_of_ge b) (mul_lt_mul_of_pos_right h (by positivity))

theorem band_cost {c p w : ℝ}
    (hw : -1 ≤ w) (hu : w ≤ 3/10)
    (hp : 2/5 ≤ p) (ht : p ≤ 515/1000)
    (hc : 0 ≤ c) (h1 : c ≤ 1)
    (h2 : 1/5 ≤ w → c ≤ 7/10) :
    4*c^2+11*(w+p)^2 ≤ 99/10 := by
  rcases le_total w (1/5) with h | h
  · have cs : c^2 ≤ 1 := by nlinarith
    have ws : (w+p)^2 ≤ (715/1000:ℝ)^2 := by
      have l : -(715/1000:ℝ) ≤ w+p := by linarith
      have u : w+p ≤ (715/1000:ℝ) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr l)]
    linarith
  · have cs : c^2 ≤ (7/10:ℝ)^2 := by nlinarith [h2 h]
    have ws : (w+p)^2 ≤ (815/1000:ℝ)^2 := by
      have u : w+p ≤ (815/1000:ℝ) := by linarith
      nlinarith
    linarith

theorem band_variance_z {h n q : ℝ} (hq : 0 ≤ q)
    (hz : q ≤ 4*h+1455/1000*n) :
    q^2 ≤ 20*h^2+11*n^2 := by
  have u : q^2 ≤ (4*h+1455/1000*n)^2 := by nlinarith
  linarith [sq_nonneg (2*h-2*(1455/1000)*n),sq_nonneg n]

theorem band_corner {vx vz h n t q gram cost : ℝ}
    (hx : vx+11*n^2 ≤ 99/10*t^2)
    (hq : 0 ≤ q)
    (hz : q ≤ 4*h+1455/1000*n) (hv : vz = q^2)
    (hg : 0 ≤ gram)
    (hc : gram+(2*h^2+99/100*t^2)/50000 ≤ cost) :
    (vx+vz)/500000 ≤ cost := by
  linarith [band_variance_z hq hz]

theorem band_gap_bits {ι : Type} [Fintype ι] (weight cost : ι → ℝ)
    {g vx vz z : ℝ}
    (hn : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (h : ∀ i, (vx+vz)/500000 ≤ cost i)
    (hz : ∑ i, weight i * cost i ≤ 1-z)
    (ht : Real.exp (-(Real.log 2*g)) ≤ z) :
    (vx+vz)/(500000*Real.log 2) ≤ g := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (averaged_cost weight cost hn hs h).trans hz
  have h2 := (Real.add_one_le_exp (-(Real.log 2*g))).trans ht
  rw [div_le_iff₀ (by positivity)]
  linarith

end CQC.Rotation
