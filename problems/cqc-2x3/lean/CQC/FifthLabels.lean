import CQC.TileRoute

/-! Only two entries of the unrestricted catalogue are needed
for the remaining signed moment calculation. -/
namespace CQC.Cover.Boxes.Recorded.Fifth
open Fixed Finset

def endpoint : FreeLabel → ℤ
  | .T01 => 75000000
  | .T02 => 75000000
  | .T03 => 75000000
  | .T04 => 90000000
  | .T05 => 90000000
  | .T06 => 90000000
  | .T07 => 90000000
  | .T08 => 90000000
  | .T09 => 90000000
  | .U01 => 20000000
  | .U02 => 20000000
  | .U03 => 50000000
  | .U04 => 50000000
  | .U05 => 20000000
  | .U06 => 20000000
  | .U07 => 20000000
  | .U08 => 20000000
  | .U09 => 20000000
  | .U10 => 50000000
  | .U11 => 50000000
  | .U12 => 50000000
  | .U13 => 50000000
  | .U14 => 50000000
  | .U15 => 50000000
  | .U16 => 50000000
  | .U17 => 75000000
  | .U18 => 75000000
  | .U19 => 75000000
  | .U20 => 75000000
  | .U21 => 75000000
  | .U22 => 75000000
  | .U23 => 75000000
  | .U24 => 75000000

def delta : FreeLabel → ℤ
  | .T01 => T01.dData 1 5
  | .T02 => T02.dData 1 5
  | .T03 => T03.dData 1 5
  | .T04 => T04.dData 1 5
  | .T05 => T05.dData 1 5
  | .T06 => T06.dData 1 5
  | .T07 => T07.dData 1 5
  | .T08 => T08.dData 1 5
  | .T09 => T09.dData 1 5
  | .U01 => U01.dData 1 5
  | .U02 => U02.dData 1 5
  | .U03 => U03.dData 1 5
  | .U04 => U04.dData 1 5
  | .U05 => U05.dData 1 5
  | .U06 => U06.dData 1 5
  | .U07 => U07.dData 1 5
  | .U08 => U08.dData 1 5
  | .U09 => U09.dData 1 5
  | .U10 => U10.dData 1 5
  | .U11 => U11.dData 1 5
  | .U12 => U12.dData 1 5
  | .U13 => U13.dData 1 5
  | .U14 => U14.dData 1 5
  | .U15 => U15.dData 1 5
  | .U16 => U16.dData 1 5
  | .U17 => U17.dData 1 5
  | .U18 => U18.dData 1 5
  | .U19 => U19.dData 1 5
  | .U20 => U20.dData 1 5
  | .U21 => U21.dData 1 5
  | .U22 => U22.dData 1 5
  | .U23 => U23.dData 1 5
  | .U24 => U24.dData 1 5

def skew : FreeLabel → ℤ
  | .T01 => T01.skewNumerator
  | .T02 => T02.skewNumerator
  | .T03 => T03.skewNumerator
  | .T04 => T04.skewNumerator
  | .T05 => T05.skewNumerator
  | .T06 => T06.skewNumerator
  | .T07 => T07.skewNumerator
  | .T08 => T08.skewNumerator
  | .T09 => T09.skewNumerator
  | .U01 => U01.skewNumerator
  | .U02 => U02.skewNumerator
  | .U03 => U03.skewNumerator
  | .U04 => U04.skewNumerator
  | .U05 => U05.skewNumerator
  | .U06 => U06.skewNumerator
  | .U07 => U07.skewNumerator
  | .U08 => U08.skewNumerator
  | .U09 => U09.skewNumerator
  | .U10 => U10.skewNumerator
  | .U11 => U11.skewNumerator
  | .U12 => U12.skewNumerator
  | .U13 => U13.skewNumerator
  | .U14 => U14.skewNumerator
  | .U15 => U15.skewNumerator
  | .U16 => U16.skewNumerator
  | .U17 => U17.skewNumerator
  | .U18 => U18.skewNumerator
  | .U19 => U19.skewNumerator
  | .U20 => U20.skewNumerator
  | .U21 => U21.skewNumerator
  | .U22 => U22.skewNumerator
  | .U23 => U23.skewNumerator
  | .U24 => U24.skewNumerator


theorem skew_nonneg : ∀ i, 0 ≤ skew i := by decide +kernel

noncomputable section

theorem theta (i : FreeLabel) : i.atom.θ = (skew i:ℝ)/10000000000000 := by
  cases i <;> rfl

theorem center (i : FreeLabel) : i.atom.p.p = (endpoint i:ℝ)/100000000 := by
  cases i <;> simp only [endpoint,Int.cast_ofNat] <;> rfl

theorem cost (i : FreeLabel) : i.atom.p.cost = 1 := by
  cases i <;> rfl

theorem entry (i : FreeLabel) : i.atom.D 1 5 = (delta i:ℝ)/10000000000000 := by
  cases i <;> rfl

theorem mixed {r : Entry} {u v : ℝ} (hk : r.kind ≠ .bounded)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (r.freeAtom u v).θ := by
  change 0 ≤ ∑ i : FreeLabel, (1:ℝ) * (i.atom.atPoint (r.z v) (r.freeMix u v i)).θ
  refine sum_nonneg fun i _ => ?_
  have hd : 0 ≤ (r.freeMix u v i).d := (r.weight hk (indexFree i) hu hv).2.1
  have ht : 0 ≤ i.atom.θ := by
    rw [theta]
    exact div_nonneg (by exact_mod_cast skew_nonneg i) (by norm_num)
  exact mul_nonneg zero_le_one (mul_nonneg hd (mul_nonneg ht (sq_nonneg _)))

theorem weighted (a : UAtom) (w : Weight) (z : ℝ) :
    (a.atPoint z w).D 1 5 = w.d*a.D 1 5*(a.p.factor z)^2 := by
  have hu : degU 1 + degU 5 = 2 := rfl
  have hv : degV 1 = 1 := rfl
  have hv' : degV 5 = 1 := rfl
  simp only [UAtom.atPoint,weights,slice,hu,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,if_false,if_true,mul_zero,zero_add,rescale,
    scaleAt,hv,hv',one_pow,one_mul,pow_one]
  ring

theorem column (r : Entry) (u v : ℝ) :
    (r.freeAtom u v).D 1 5 = ∑ i : FreeLabel, (r.freeMix u v i).d *
      ((delta i : ℝ)/10000000000000) * (i.atom.p.factor (r.z v))^2 := by
  simp only [Entry.freeAtom,freeSum,Atom.combine,one_mul,weighted,entry]

end
end CQC.Cover.Boxes.Recorded.Fifth
