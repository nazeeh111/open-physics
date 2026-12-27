import CQC.FifthEdge
import CQC.CornerWhole

/-! The spectral factors are at most one. On each tail tile it
suffices to use the right and upper endpoints of the mean intervals
and check a linear form at the four vertices. -/
namespace CQC.Cover.Boxes.Recorded.TailBound
open Fixed Fifth CQC.Cover.MomentBlock.Corner Finset

def count (r : Entry) (n : ℕ) : ℤ := ∑ i : FreeLabel, D r n i * skew i

def numerator (x z t b k : ℤ) : ℤ :=
  let m := (100000000:ℤ)
  let a := (10000000000000:ℤ)
  2*t*(3*m^2+2*x*m+3*x^2)*m^2 + 9*b*a*(m+x)^2*(m+z)^2 + 6*k*a*x^2*m^2

def denominator := 4*(10000000000000:ℤ)*100000000000*100000000^4

def one (r : Entry) (n : ℕ) : Bool :=
  decide (5*numerator r.region.right r.region.high (count r n)
    (sample r.params n 2) (sample r.params n 1) ≤ denominator)

def check (r : Entry) := Mode.four (one r)

noncomputable section

theorem factor_le (i : FreeLabel) {z : ℝ} (hz : 0 ≤ z) (ht : z < 1) :
    i.atom.p.factor z ≤ 1 := by
  rw [Pivot.factor,cost,one_mul,one_mul]
  split
  next h =>
    rw [div_le_iff₀ (sub_pos.mpr ht),one_mul]
    exact sub_le_sub_left h _
  next h =>
    rw [div_le_iff₀ (show 0 < 1+z by positivity),one_mul]
    exact add_le_add le_rfl (le_of_not_ge h)

def plain (r : Entry) (u v : ℝ) :=
  ∑ i : FreeLabel, (r.freeMix u v i).d*i.atom.θ

def portion (r : Entry) (n : ℕ) := (count r n:ℝ)/(100000000000*10000000000000)

theorem mixed_le {r : Entry} {u v : ℝ} (hk : r.kind ≠ .bounded)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 ≤ r.z v) (ht : r.z v < 1) :
    (r.freeAtom u v).θ ≤ plain r u v := by
  simp only [Entry.freeAtom,freeSum,Atom.combine,one_mul,plain,UAtom.atPoint]
  refine sum_le_sum fun i _ => ?_
  have hd : 0 ≤ (r.freeMix u v i).d := (r.weight hk (indexFree i) hu hv).2.1
  have hp : 0 ≤ i.atom.θ := by
    rw [theta]; exact div_nonneg (by exact_mod_cast skew_nonneg i) (by norm_num)
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp ?_) hd
  have h := factor_le i hz ht
  have h' := i.atom.p.positive hz ht
  nlinarith only [h,h',mul_le_mul_of_nonneg_left h h'.le]

theorem plain_eq (r : Entry) (u v : ℝ) :
    plain r u v = join u (join v (portion r 0) (portion r 1))
      (join v (portion r 2) (portion r 3)) := by
  simp only [plain,portion,count,Int.cast_sum,sum_div,sum_join]
  refine sum_congr rfl fun i _ => ?_
  rw [interpolation,theta]
  simp only [Int.cast_mul,join]
  ring

theorem cleared (x z : ℕ) (t b k : ℤ) :
    tailWeight (Geometry.coord x) (Geometry.coord z)
      ((t:ℝ)/(100000000000*10000000000000)) ((b:ℝ)/100000000000) ((k:ℝ)/100000000000) =
      (numerator x z t b k:ℝ)/denominator := by
  simp only [tailWeight,traceLimit,Geometry.coord,denominator,numerator,
    Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
  ring

theorem point {r : Entry} {n : ℕ} (h : one r n = true) :
    tailWeight (Geometry.coord r.region.right) (Geometry.coord r.region.high)
      (portion r n) (sampleReal r.params n 2) (sampleReal r.params n 1) ≤ 1/5 := by
  rw [one,decide_eq_true_eq] at h
  rw [portion,sampleReal,sampleReal,cleared]
  have hd : (0:ℝ) < denominator := by exact_mod_cast (by decide : 0 < denominator)
  rw [div_le_div_iff₀ hd (by norm_num : (0:ℝ)<5),one_mul,mul_comm]
  exact_mod_cast h

end
end CQC.Cover.Boxes.Recorded.TailBound
