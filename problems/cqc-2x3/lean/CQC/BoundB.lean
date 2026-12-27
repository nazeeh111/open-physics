import CQC.BoundPlain
import CQC.BoundCosts
import CQC.UnitScale

/-! The bounded comparison. Each matrix entry is built out of
enclosures on a common domain. The proof below uses the exact
trial heights, including when the height is not constant. -/
noncomputable section
namespace CQC.Cover.Boxes.Enclose
open CQC.Cover.Grid Recorded CQC.Testing.Trial
variable {V : Zone}

def bForm (L : Frame V) (p : ArrayAt V) (h : Bound V) (i : ℕ) (z : Bound V) :=
  initial L (bRead p h i) h (p (i+19)) (p (i+20)) (p (i+21)) (p (i+22)) (p (i+23)) z z

def bRow (L : Frame V) (p : ArrayAt V) (h : Bound V) (i : ℕ) (x z D E : Bound V) :=
  direction L (bRead p h i) h (p (i+19)) (p (i+20)) (p (i+17)) (p (i+18)) x z D E 1

def prepareB (p : ArrayAt V) (x z dx ex dz ez : Bound V) (N D : Block V) : Plain V 2 :=
  let L := standard V
  let R := flip L
  let h := p 0
  let k := two-h
  let E := bForm L p h 6 z + bForm R p k 30 x -
    (Bound.fraction 1 100000000 : Bound V) • reserve V -
    (p 2 • band L x + p 3 • band R z + p 4 • spend L x z + p 5 • spend R z x)
  let F := p 4 • recover L x z + p 5 • recover R z x
  ⟨E-N,E-N+F+D,![bRow L p h 6 x z dz ez,bRow R p k 30 z x dx ex],![h,k]⟩

variable (t : V.Domain)

theorem bForm_at (L : Frame V) (p : ArrayAt V) (h : Bound V) (i : ℕ) (z : Bound V)
    (hh : 0 < h.real t) :
    mat t (bForm L p h i z) =
    (boundedPlan (vec t p) (h.real t) i).initialForm (mat t L) 1 1 (z.real t) := by
  have hp : 0 < (boundedMoment (vec t p) (h.real t) i).h := hh
  rw [bForm,initial_at,bRead_at,boundedPlan,Raw.ordinary_initial _ hp]
  rfl

theorem bRow_at (L : Frame V) (p : ArrayAt V) (h : Bound V) (i : ℕ) (x z D E : Bound V)
    (hh : 0 < h.real t) (hd : D.real t = d (z.real t)) (he : E.real t = e (z.real t)) :
    vec t (bRow L p h i x z D E) =
    (boundedPlan (vec t p) (h.real t) i).trialRow (mat t L) 1 1 (x.real t) (z.real t) := by
  have hp : 0 < (boundedMoment (vec t p) (h.real t) i).h := hh
  rw [bRow,direction_at,bRead_at,hd,he,Bound.real_one,boundedPlan,Raw.ordinary_direction _ hp]
  rfl

theorem prepareB_at (p : ArrayAt V) (x z dx ex dz ez : Bound V) (N D : Block V) (m : Atom)
    (hb : BBase (vec t p)) (hn : mat t N = m.N) (hd : mat t D = m.D)
    (hdx : dx.real t = d (x.real t)) (hex : ex.real t = e (x.real t))
    (hdz : dz.real t = d (z.real t)) (hez : ez.real t = e (z.real t)) :
    (prepareB p x z dx ex dz ez N D).Agrees t
      ((boundedCase (vec t p) m).system (x.real t) (z.real t)) := by
  have hh : 0 < (p 0).real t := hb.forward.1
  have hk : 0 < (two-p 0).real t := by
    rw [Bound.real_sub,two_at_real]
    exact hb.reverse.1
  have ef := bForm_at t (standard V) p (p 0) 6 z hh
  have eg := bForm_at t (flip (standard V)) p (two-p 0) 30 x hk
  have em := bRow_at t (standard V) p (p 0) 6 x z dz ez hh hdz hez
  have en := bRow_at t (flip (standard V)) p (two-p 0) 30 z x dx ex hk hdx hex
  simp only [Plain.Agrees,prepareB,mat_add,mat_sub,mat_scale,ef,eg,em,en,pair_at,two_at,
    reserve_at,band_at,spend_at,recover_at,hn,hd,flip_at,standard_at,Bound.real_sub,
    two_at_real,Bound.real_fraction,Int.cast_one,Int.cast_ofNat]
  exact ⟨rfl,rfl,rfl,rfl⟩

end CQC.Cover.Boxes.Enclose
