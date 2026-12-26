import CQC.WeylPattern
import CQC.RectCatalog

/-! Integer test for every entry of both rescaled coefficient matrices. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed CQC.Cover.Boxes CQC.Cover.Weyl.Square
open CQC.Cover.Boxes.Fixed

def whole (A : Entries) : Coeff := fun i j => (A i j:ℝ)

def cents (a : ℤ) : ℝ := (a:ℝ)/100

def integralScale (a b : ℤ) : Fin 7 → ℤ :=
  ![10000*a, 10000*b, 100*a^2, 100*b^2, 100*a*b, a^2*b, a*b^2]

theorem integralScale_eq (a b : ℤ) (i : Fin 7) :
    scaleAt (cents a) (cents b) i = (integralScale a b i:ℝ)/1000000 := by
  fin_cases i <;> norm_num [scaleAt,cents,degU,degV,integralScale] <;> ring

/-- The factor 192 clears the two Jordan averages, the two placements of
the density in the bilinear pairing, and the factor two in the trace. -/
def Fits (a b d : ℤ) (M P : Entries) : Prop :=
  ∀ i j, (12*10^25:ℤ)*P i j = -d*M i j*integralScale a b i*integralScale a b j

def SkewFits (a b d t k : ℤ) : Prop :=
  (12*10^25:ℤ)*k = -d*t*a^2*b^2*10000

theorem Fits.coordinates {a b d : ℤ} {M P : Entries} (h : Fits a b d M P) :
    (192:ℝ) • whole P =
      (-(16*(d:ℝ))) • rescale (decode M) (cents a) (cents b) := by
  funext i j
  have he := congrArg (fun x : ℤ => (x:ℝ)) (h i j)
  push_cast at he
  simp only [Pi.smul_apply,smul_eq_mul,whole,rescale,decode,integralScale_eq]
  linarith only [he]

theorem SkewFits.coordinate {a b d t k : ℤ} (h : SkewFits a b d t k) :
    (192:ℝ)*k = -(16*(d:ℝ))*((t:ℝ)/10000000000000*cents a^2*cents b^2) := by
  have he := congrArg (fun x : ℤ => (x:ℝ)) (show (12*10^25:ℤ)*k = -d*t*a^2*b^2*10000 from h)
  push_cast at he
  unfold cents
  linarith only [he]

theorem scale_main (w : Coeffs) (A F : Coeff) (θ k : ℝ) :
    (k:ℂ) * main w A F θ = main w (k • A) (k • F) (k*θ) := by
  simp only [main,arithmetic,priced,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,← mul_sum]
  ring

theorem read_scaled {a b d t k : ℤ} {M D P Q : Entries}
    (hp : Fits a b d M P) (hq : Fits a b d D Q) (hk : SkewFits a b d t k) (w : Coeffs) :
    (192:ℂ) * main w (whole P) (whole Q) k =
      -((16*(d:ℝ):ℝ):ℂ) * main w (rescale (decode M) (cents a) (cents b))
        (rescale (decode D) (cents a) (cents b)) ((t:ℝ)/10000000000000*cents a^2*cents b^2) := by
  rw [← Complex.ofReal_neg,show (192:ℂ) = ((192:ℝ):ℂ) by norm_num,
    scale_main,scale_main,hp.coordinates,hq.coordinates,hk.coordinate]

end CQC.Cover.Weyl.Rectangle
end

/-! Final comparison rules on bounded and unrestricted first coordinates. -/

noncomputable section
namespace CQC.Cover.Weyl.Rectangle
open CQC.Cover.Physical Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate

open CQC.Testing CQC.Cover.Physical.Bloch CQC.Cover.Boundary CQC.Cover.Packed CQC.Cover.Boxes CQC.Cover.Weyl.Square
open CQC.Cover.Boxes.Fixed

theorem rows_append (p r : InstanceList) :
    rows (p++r) = rows p ++ rows r := by
  induction p with
  | nil => rfl
  | cons a l ih => obtain ⟨x,y⟩ := a; rw [List.cons_append,rows,rows,List.cons_append,ih]

theorem good_append {p r : InstanceList} (hp : good p) (hr : good r) : good (p++r) := by
  induction p with
  | nil => exact hr
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    rw [good] at hp
    rw [List.cons_append,good]
    exact ⟨hp.1,ih hp.2⟩

def weight (d : ℤ) : ℝ := 16*d

theorem certified {a b d t k : ℤ} {M D P Q : Entries} {L R : Limit}
    (ha : 0 < cents a) (hb : 0 < cents b) (hd : 0 < d)
    (hp : Fits a b d M P) (hq : Fits a b d D Q) (hk : SkewFits a b d t k)
    {u : InstanceList} (hu : good u) (hs : smallMultipliers u = true)
    (he : ∀ w, Square.total (rows u) w = 192*main w (whole P) (whole Q) k)
    {r : Batch} (hn : Negative (L.divide (cents a)) (R.divide (cents b)) r)
    {q : Plan} (hz : q.accepts ((bundle u).merge r) = true) :
    Comparison (decode M) (decode D) ((t:ℝ)/10000000000000) L.test R.test := by
  apply Check.transfer ha hb
  have hm : 0 < weight d := mul_pos (by norm_num) (Int.cast_pos.mpr hd)
  exact prove_check hm (fun w => (he w).trans (read_scaled hp hq hk w)) (bundle_encoded hu hs) hn hz

theorem certified_bounded {a b d k : ℤ} {M D P Q : Entries} {x z e : ℝ}
    (ha : 0 < cents a) (hb : 0 < cents b) (hd : 0 < d)
    (hp : Fits a b d M P) (hq : Fits a b d D Q) (hk : SkewFits a b d 0 k)
    {u : InstanceList} (hu : good u) (hs : smallMultipliers u = true)
    (he : ∀ w, Square.total (rows u) w = 192*main w (whole P) (whole Q) k)
    {r : Batch} (hn : Negative ((bandLimit x e).divide (cents a)) ((bandLimit z e).divide (cents b)) r)
    {q : Plan} (hz : q.accepts ((bundle u).merge r) = true) :
    Comparison (decode M) (decode D) 0 (Band x e) (Band z e) := by
  rw [show (0:ℝ) = ((0:ℤ):ℝ)/10000000000000 by norm_num]
  exact certified (L := bandLimit x e) (R := bandLimit z e) ha hb hd hp hq hk hu hs he hn hz

theorem certified_unbounded {a b d t k : ℤ} {M D P Q : Entries} {z : ℝ}
    (ha : 0 < cents a) (hb : 0 < cents b) (hd : 0 < d)
    (hp : Fits a b d M P) (hq : Fits a b d D Q) (hk : SkewFits a b d t k)
    {u : InstanceList} (hu : good u) (hs : smallMultipliers u = true)
    (he : ∀ w, Square.total (rows u) w = 192*main w (whole P) (whole Q) k)
    {r : Batch} (hn : Negative .unbounded ((bandLimit z 0).divide (cents b)) r)
    {q : Plan} (hz : q.accepts ((bundle u).merge r) = true) :
    Comparison (decode M) (decode D) ((t:ℝ)/10000000000000) (fun _ => True) (Band z 0) :=
  certified (L := .unbounded) (R := bandLimit z 0) ha hb hd hp hq hk hu hs he hn hz

end CQC.Cover.Weyl.Rectangle
end
