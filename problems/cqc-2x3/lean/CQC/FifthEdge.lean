import CQC.FifthPivots
import CQC.CornerLayout

/-! Exact edge sums for the varying entry D(1,5). The two
edge values are evaluated at the same spectral coordinate z.
The x-coordinate enters only through affine interpolation. -/
noncomputable section
namespace CQC.Cover.Boxes.Recorded.Fifth
open Fixed CQC.Cover.MomentBlock.Corner Finset

def charge (r : Entry) (n : ℕ) (z : ℝ) := ∑ i : FreeLabel,
  (D r n i:ℝ)*(delta i:ℝ)*(i.atom.p.factor z)^2

def edge (r : Entry) (n : ℕ) (v : ℝ) :=
  join v (charge r n (r.z v)) (charge r (n+1) (r.z v)) /
    (100000000000*10000000000000)

def edgeParams (r : Entry) (n : ℕ) (v : ℝ) (i : ℕ) :=
  join v ((signedWord r.params (4*i+n):ℝ)/100000000000)
    ((signedWord r.params (4*i+(n+1)):ℝ)/100000000000)

theorem parameters (r : Entry) (u v : ℝ) :
    r.atParam u v = fun i => join u (edgeParams r 0 v i) (edgeParams r 2 v i) := by
  funext i
  rw [Entry.atParam,interpolate_join]
  rfl

theorem interpolation (r : Entry) (i : FreeLabel) (u v : ℝ) :
    (r.freeMix u v i).d =
    join u (join v ((D r 0 i:ℝ)/100000000000) ((D r 1 i:ℝ)/100000000000))
           (join v ((D r 2 i:ℝ)/100000000000) ((D r 3 i:ℝ)/100000000000)) := by
  dsimp only [Entry.freeMix,triple,Weight.blend,readWeight,D]
  simp only [interpolate_join,Int.cast_natCast,Nat.add_zero]

theorem sum_join {ι : Type} [Fintype ι] (u : ℝ) (f g : ι → ℝ) :
    join u (∑ i, f i) (∑ i, g i) = ∑ i, join u (f i) (g i) := by
  simp only [join,mul_sum,sum_add_distrib]

theorem entry_edge (r : Entry) (u v : ℝ) :
    (r.freeAtom u v).D 1 5 = join u (edge r 0 v) (edge r 2 v) := by
  rw [column]
  simp only [edge,charge,sum_join,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [interpolation]
  norm_num only [Nat.reduceAdd]
  unfold join
  ring

theorem edge_formula {r : Entry} {n : ℕ} (hl : located r n) (hr : located r (n+1))
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    edge r n v =
      (join v (subtotal r n true) (subtotal r (n+1) true) / pos (r.z v)^2 +
       join v (subtotal r n false) (subtotal r (n+1) false) / neg (r.z v)^2) /
        (100000000000*10000000000000) := by
  rw [edge,charge,charge,full_sum hl (InBand.band r hv),full_sum hr (InBand.band r hv)]
  unfold join
  ring

end CQC.Cover.Boxes.Recorded.Fifth
