import CQC.FifthEdge

/-! The entry D(1,2) in the unrestricted cost has spectral
degree one. Its weights are the same as those of D(1,5). -/
namespace CQC.Cover.Boxes.Recorded.Fifth
open Fixed CQC.Cover.MomentBlock.Corner Finset

def delta12 : FreeLabel → ℤ
  | .T01 => T01.dData 1 2
  | .T02 => T02.dData 1 2
  | .T03 => T03.dData 1 2
  | .T04 => T04.dData 1 2
  | .T05 => T05.dData 1 2
  | .T06 => T06.dData 1 2
  | .T07 => T07.dData 1 2
  | .T08 => T08.dData 1 2
  | .T09 => T09.dData 1 2
  | .U01 => U01.dData 1 2
  | .U02 => U02.dData 1 2
  | .U03 => U03.dData 1 2
  | .U04 => U04.dData 1 2
  | .U05 => U05.dData 1 2
  | .U06 => U06.dData 1 2
  | .U07 => U07.dData 1 2
  | .U08 => U08.dData 1 2
  | .U09 => U09.dData 1 2
  | .U10 => U10.dData 1 2
  | .U11 => U11.dData 1 2
  | .U12 => U12.dData 1 2
  | .U13 => U13.dData 1 2
  | .U14 => U14.dData 1 2
  | .U15 => U15.dData 1 2
  | .U16 => U16.dData 1 2
  | .U17 => U17.dData 1 2
  | .U18 => U18.dData 1 2
  | .U19 => U19.dData 1 2
  | .U20 => U20.dData 1 2
  | .U21 => U21.dData 1 2
  | .U22 => U22.dData 1 2
  | .U23 => U23.dData 1 2
  | .U24 => U24.dData 1 2

def term12 (r : Entry) (n : ℕ) (i : FreeLabel) (up : Bool) : ℤ :=
  if decide (endpoint i ≤ r.region.low) = up then
    D r n i * delta12 i * (if up then 100000000 + endpoint i else 100000000 - endpoint i)
  else 0

def subtotal12 (r : Entry) (n : ℕ) (up : Bool) := ∑ i : FreeLabel, term12 r n i up


noncomputable section

theorem entry12 (i : FreeLabel) : i.atom.D 1 2 = (delta12 i:ℝ)/10000000000000 := by
  cases i <;> rfl

theorem weighted12 (a : UAtom) (w : Weight) (z : ℝ) :
    (a.atPoint z w).D 1 2 = w.d*a.D 1 2*a.p.factor z := by
  have hu : degU 1 + degU 2 = 2 := rfl
  have hv : degV 1 = 1 := rfl
  have hv' : degV 2 = 0 := rfl
  simp only [UAtom.atPoint,weights,slice,hu,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,if_false,if_true,mul_zero,zero_add,rescale,
    scaleAt,hv,hv',one_pow,one_mul,pow_one,pow_zero,mul_one]
  ring

theorem column12 (r : Entry) (u v : ℝ) :
    (r.freeAtom u v).D 1 2 = ∑ i : FreeLabel, (r.freeMix u v i).d *
      ((delta12 i : ℝ)/10000000000000) * i.atom.p.factor (r.z v) := by
  simp only [Entry.freeAtom,freeSum,Atom.combine,one_mul,weighted12,entry12]

variable {r : Entry} {z : ℝ} {n : ℕ}

theorem side12 (h : located r n) (hz : InBand r z) (i : FreeLabel) :
    (D r n i:ℝ)*(delta12 i:ℝ)*(i.atom.p.factor z) =
      (term12 r n i true:ℝ)/(pos z) + (term12 r n i false:ℝ)/(neg z) := by
  by_cases e : endpoint i ≤ r.region.low
  · have hi : i.atom.p.p ≤ z := by
      rw [center]
      apply le_trans _ hz.lo
      unfold Geometry.coord
      exact div_le_div_of_nonneg_right (by exact_mod_cast e) (by norm_num)
    rw [upper i hi]
    simp only [term12,decide_eq_true e,Bool.true_eq_false,if_false,if_true,Int.cast_mul,
      Int.cast_add,Int.cast_ofNat,Int.cast_zero,zero_div,add_zero]
    ring
  rcases (h i).resolve_left e with hi | hi
  · have hl : z ≤ i.atom.p.p := by
      rw [center]
      apply le_trans hz.hi
      unfold Geometry.coord
      exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num)
    rw [lower i hl]
    simp only [term12,decide_eq_false e,Bool.false_eq_true,if_false,if_true,Int.cast_mul,
      Int.cast_sub,Int.cast_ofNat,Int.cast_zero,zero_div,zero_add]
    ring
  simp [term12,hi]

theorem full_sum12 (h : located r n) (hz : InBand r z) :
    (∑ i : FreeLabel, (D r n i:ℝ)*(delta12 i:ℝ)*(i.atom.p.factor z)) =
      (subtotal12 r n true:ℝ)/(pos z) + (subtotal12 r n false:ℝ)/(neg z) := by
  simp only [subtotal12,Int.cast_sum,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun i _ => side12 h hz i

def charge12 (r : Entry) (n : ℕ) (z : ℝ) := ∑ i : FreeLabel,
  (D r n i:ℝ)*(delta12 i:ℝ)*(i.atom.p.factor z)

def edge12 (r : Entry) (n : ℕ) (v : ℝ) :=
  join v (charge12 r n (r.z v)) (charge12 r (n+1) (r.z v)) /
    (100000000000*10000000000000)

theorem entry_edge12 (r : Entry) (u v : ℝ) :
    (r.freeAtom u v).D 1 2 = join u (edge12 r 0 v) (edge12 r 2 v) := by
  rw [column12]
  simp only [edge12,charge12,sum_join,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [interpolation]
  norm_num only [Nat.reduceAdd]
  unfold join
  ring

theorem edge_formula12 {r : Entry} {n : ℕ} (hl : located r n) (hr : located r (n+1))
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    edge12 r n v =
      (join v (subtotal12 r n true) (subtotal12 r (n+1) true) / pos (r.z v) +
       join v (subtotal12 r n false) (subtotal12 r (n+1) false) / neg (r.z v)) /
        (100000000000*10000000000000) := by
  rw [edge12,charge12,charge12,full_sum12 hl (InBand.band r hv),full_sum12 hr (InBand.band r hv)]
  unfold join
  ring

end
end CQC.Cover.Boxes.Recorded.Fifth
