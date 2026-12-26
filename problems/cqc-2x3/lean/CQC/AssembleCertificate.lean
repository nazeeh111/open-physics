import CQC.AssembleUnrestricted
import CQC.AssembleAtoms
import CQC.BoxRegion

/-! The varying rectangle checks use only real scalar data. The
two finite atom families are independent of the point of the tile. -/
noncomputable section
namespace CQC.Cover.Boxes
open CQC.Cover.Geometry

variable {ι κ : Type} [Fintype ι] [Fintype κ]

inductive Local (B : ι → BAtom) (U : κ → UAtom) (x z : ℝ) : Prop
 | bounded (r : Bounded) (w : ι × Bool → ℝ) (v : r.Valid x z)
     (hw : ∀ i, 0 ≤ w i) (hn : r.N = (boundedSum B w x z).N)
     (hd : r.D = (boundedSum B w x z).D)
 | unrestricted (r : FreePlan) (w : κ → Weight) (v : r.Valid x z)
     (hw : ∀ i, (w i).Valid) (he : r.atom = freeSum U w z)
 | tail (r : TailPlan) (w : κ → Weight) (v : r.Valid x z)
     (hw : ∀ i, (w i).Valid) (he : r.atom = freeSum U w z)

def TileTests (B : ι → BAtom) (U : κ → UAtom) : Prop :=
  ∀ s ∈ strips, ∀ t ∈ s.tiles,
    Holds (fun x z => 0 < x → x ≤ z → x^2+z^2 < 1 → Local B U x z) t

variable {B : ι → BAtom} {U : κ → UAtom}

theorem Local.atPoint {x z : ℝ} (h : Local B U x z)
    (hb : ∀ i, (B i).Test) (hu : ∀ i, (U i).Test)
    (hx : 0 < x) (hxz : x ≤ z) (hd : x^2+z^2 < 1) : At x z := by
  have hz := hx.trans_le hxz
  have hx1 : x < 1 := by nlinarith only [hd,sq_nonneg z,sq_nonneg (x-1)]
  have hz1 : z < 1 := by nlinarith only [hd,sq_nonneg x,sq_nonneg (z-1)]
  cases h with
  | bounded r w v hw hn hd' =>
    apply v.atPoint hx hz hd
    intro C D F hc
    rw [hn,hd']
    exact bounded_sum hb hw hx.le hx1 hz.le hz1 hc
  | unrestricted r w v hw he =>
    apply v.atPoint hx hz hd
    intro C D F hc
    rw [he]
    exact free_sum hu hw hz.le hz1 hc
  | tail r w v hw he =>
    apply v.atPoint hx hz hd
    intro C D F hc
    rw [he]
    exact free_sum hu hw hz.le hz1 hc

theorem check_tiles (hb : ∀ i, (B i).Test) (hu : ∀ i, (U i).Test)
    (ht : TileTests B U) : Checks := by
  intro s hs t hst x z ha hb' hc he hx hxz hd
  exact (ht s hs t hst x z ha hb' hc he hx hxz hd).atPoint hb hu hx hxz hd

end CQC.Cover.Boxes
