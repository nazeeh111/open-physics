import CQC.FifthLabels
import CQC.CornerConvex

/-! At an unrestricted pivot the relevant entry uses the square
of the spectral factor. Split its numerator into two integer sums.
For an inactive label the summand is zero on either side. -/
namespace CQC.Cover.Boxes.Recorded.Fifth
open Fixed Finset CQC.Cover.Packed CQC.Cover.MomentBlock.Corner

def D (r : Entry) (n : ℕ) (i : FreeLabel) : ℤ :=
  (magnitude (word 128 r.bank (4*(indexFree i).val+n)) 2 : ℤ)

def located (r : Entry) (n : ℕ) :=
  ∀ i : FreeLabel, endpoint i ≤ r.region.low ∨ (r.region.high:ℤ) ≤ endpoint i ∨ D r n i = 0

instance locatedDec (r : Entry) (n : ℕ) : Decidable (located r n) := by
  unfold located
  infer_instance

def term (r : Entry) (n : ℕ) (i : FreeLabel) (up : Bool) : ℤ :=
  if decide (endpoint i ≤ r.region.low) = up then
    D r n i * delta i * (if up then 100000000 + endpoint i else 100000000 - endpoint i)^2
  else 0

def subtotal (r : Entry) (n : ℕ) (up : Bool) := ∑ i : FreeLabel, term r n i up

noncomputable section

def pos (z : ℝ) := 100000000 + 100000000*z
def neg (z : ℝ) := 100000000 - 100000000*z

theorem pos_gt {z : ℝ} (hz : 0 ≤ z) : 0 < pos z := by
  unfold pos; positivity

theorem neg_gt {z : ℝ} (hz : z < 1) : 0 < neg z := by
  unfold neg; linarith only [hz]

theorem upper (i : FreeLabel) {z : ℝ} (hz : i.atom.p.p ≤ z) :
    i.atom.p.factor z = (100000000 + (endpoint i:ℝ))/pos z := by
  have e : i.atom.p.factor z = (1+i.atom.p.p)/(1+z) := by
    rw [Pivot.factor,cost,one_mul,one_mul]
    split
    next h =>
      rw [le_antisymm h hz,div_self (sub_pos.mpr i.atom.p.hi).ne',
        div_self (show 0 < 1+i.atom.p.p from add_pos_of_pos_of_nonneg one_pos i.atom.p.lo).ne']
    rfl
  rw [e,center,pos,show (100000000:ℝ)+100000000*z = 100000000*(1+z) by ring,
    ← div_div]
  ring

theorem lower (i : FreeLabel) {z : ℝ} (hz : z ≤ i.atom.p.p) :
    i.atom.p.factor z = (100000000 - (endpoint i:ℝ))/neg z := by
  rw [Pivot.factor,if_pos hz,cost,one_mul,center,neg,
    show (100000000:ℝ)-100000000*z = 100000000*(1-z) by ring,
    ← div_div]
  ring

variable {r : Entry} {z : ℝ} {n : ℕ}

structure InBand (r : Entry) (z : ℝ) : Prop where
  lo : Geometry.coord r.region.low ≤ z
  hi : z ≤ Geometry.coord r.region.high

theorem InBand.band {v : ℝ} (r : Entry) (hv : v ∈ Set.Icc (0:ℝ) 1) : InBand r (r.z v) := by
  have h : Geometry.coord r.region.low ≤ Geometry.coord r.region.high := by
    unfold Geometry.coord
    exact div_le_div_of_nonneg_right (by exact_mod_cast r.dimensions.2.2.1.le) (by norm_num)
  have e := sub_nonneg.mpr h
  rw [Entry.z,axis]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hv.1 e),by
    linarith only [mul_le_of_le_one_left e hv.2]⟩

theorem side (h : located r n) (hz : InBand r z) (i : FreeLabel) :
    (D r n i:ℝ)*(delta i:ℝ)*(i.atom.p.factor z)^2 =
      (term r n i true:ℝ)/(pos z)^2 + (term r n i false:ℝ)/(neg z)^2 := by
  by_cases e : endpoint i ≤ r.region.low
  · have hi : i.atom.p.p ≤ z := by
      rw [center]
      apply le_trans _ hz.lo
      unfold Geometry.coord
      exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by norm_num)
    rw [upper i hi]
    simp only [term,decide_eq_true e,Bool.true_eq_false,if_false,if_true,Int.cast_mul,
      Int.cast_pow,Int.cast_add,Int.cast_ofNat,Int.cast_zero,zero_div,add_zero,div_pow]
    ring
  rcases (h i).resolve_left e with hi | hi
  · have hl : z ≤ i.atom.p.p := by
      rw [center]
      apply le_trans hz.hi
      unfold Geometry.coord
      exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num)
    rw [lower i hl]
    simp only [term,decide_eq_false e,Bool.false_eq_true,if_false,if_true,Int.cast_mul,
      Int.cast_pow,Int.cast_sub,Int.cast_ofNat,Int.cast_zero,zero_div,zero_add,div_pow]
    ring
  simp [term,hi]

theorem full_sum (h : located r n) (hz : InBand r z) :
    (∑ i : FreeLabel, (D r n i:ℝ)*(delta i:ℝ)*(i.atom.p.factor z)^2) =
      (subtotal r n true:ℝ)/(pos z)^2 + (subtotal r n false:ℝ)/(neg z)^2 := by
  simp only [subtotal,Int.cast_sum,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun i _ => side h hz i

end
end CQC.Cover.Boxes.Recorded.Fifth
